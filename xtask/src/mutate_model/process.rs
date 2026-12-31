//! Bounded tool process execution and temporary scratch workspace helpers for `mutate-model`.

#[cfg(unix)]
use std::os::unix::{fs::DirBuilderExt, process::ExitStatusExt};
use std::{
  fs::{self, DirBuilder},
  io::{self, Read},
  path::{Path, PathBuf},
  process::{self, Command, Stdio},
  sync::{
    atomic::{AtomicUsize, Ordering},
    mpsc,
  },
  thread,
};

use super::Stop;

const MAX_TOOL_OUTPUT: usize = 64 * 1024 * 1024;

/// What a finished command wrote (standard output, then standard error) and its exit status.
pub(super) struct Ran {
  pub(super) success: bool,
  pub(super) code: Option<i32>,
  pub(super) signal: Option<i32>,
  pub(super) output: String,
}

fn read_bounded<R: Read>(mut reader: R, limit: usize) -> Result<Vec<u8>, Option<io::Error>> {
  let mut buffer = Vec::new();
  let mut chunk = [0u8; 8192];
  loop {
    match reader.read(&mut chunk) {
      | Ok(0) => return Ok(buffer),
      | Ok(count) => {
        if buffer.len().saturating_add(count) > limit {
          return Err(None);
        }
        buffer.extend_from_slice(&chunk[..count]);
      },
      | Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
      | Err(error) => return Err(Some(error)),
    }
  }
}

pub(super) fn run_tool(command: &mut Command) -> Result<Ran, Stop> {
  let program = command.get_program().to_string_lossy().into_owned();
  let mut child = command
    .stdout(Stdio::piped())
    .stderr(Stdio::piped())
    .spawn()
    .map_err(|error| Stop::Tool(format!("{program}: {error}")))?;
  let Some(stdout) = child.stdout.take() else {
    let _ = child.kill();
    let _ = child.wait();
    return Err(Stop::Tool(format!("{program}: stdout のパイプを開けなかった")));
  };
  let Some(stderr) = child.stderr.take() else {
    let _ = child.kill();
    let _ = child.wait();
    return Err(Stop::Tool(format!("{program}: stderr のパイプを開けなかった")));
  };
  let (tx, rx) = mpsc::channel();
  let tx_out = tx.clone();
  let out_handle = thread::spawn(move || {
    let _ = tx_out.send((true, read_bounded(stdout, MAX_TOOL_OUTPUT)));
  });
  let err_handle = thread::spawn(move || {
    let _ = tx.send((false, read_bounded(stderr, MAX_TOOL_OUTPUT)));
  });
  let mut out_bytes = None;
  let mut err_bytes = None;
  for _ in 0..2 {
    match rx.recv() {
      | Ok((is_stdout, Ok(bytes))) => {
        if is_stdout {
          out_bytes = Some(bytes);
        } else {
          err_bytes = Some(bytes);
        }
      },
      | Ok((_, Err(None))) => {
        let _ = child.kill();
        let _ = child.wait();
        let _ = out_handle.join();
        let _ = err_handle.join();
        return Err(Stop::Tool(format!("{program}: 出力が上限（{MAX_TOOL_OUTPUT} バイト）を超えた")));
      },
      | Ok((_, Err(Some(error)))) => {
        let _ = child.kill();
        let _ = child.wait();
        let _ = out_handle.join();
        let _ = err_handle.join();
        return Err(Stop::Tool(format!("{program}: {error}")));
      },
      | Err(_) => {
        let _ = child.kill();
        let _ = child.wait();
        let _ = out_handle.join();
        let _ = err_handle.join();
        return Err(Stop::Tool(format!("{program}: 出力の読み取りスレッドが途中で終了した")));
      },
    }
  }
  let _ = out_handle.join();
  let _ = err_handle.join();
  let status = child.wait().map_err(|error| Stop::Tool(format!("{program}: {error}")))?;
  let mut bytes = out_bytes.unwrap_or_default();
  bytes.extend_from_slice(&err_bytes.unwrap_or_default());
  #[cfg(unix)]
  let signal = status.signal();
  #[cfg(not(unix))]
  let signal = None;
  Ok(Ran {
    success: status.success(),
    code: status.code(),
    signal,
    output: String::from_utf8_lossy(&bytes).into_owned(),
  })
}

/// A temporary directory that is removed when dropped, as `mkdtemp` in the OS temporary directory.
pub(super) struct Scratch(pub(super) PathBuf);

impl Scratch {
  pub(super) fn new(prefix: &str) -> Result<Self, Stop> {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let name = format!("{prefix}{}-{}", process::id(), NEXT.fetch_add(1, Ordering::Relaxed));
    let dir = std::env::temp_dir().join(name);
    let mut builder = DirBuilder::new();
    #[cfg(unix)]
    builder.mode(0o700);
    builder.create(&dir).map_err(|error| Stop::Tool(format!("{}: {error}", dir.display())))?;
    Ok(Self(dir))
  }
}

impl Drop for Scratch {
  fn drop(&mut self) {
    let _ = fs::remove_dir_all(&self.0);
  }
}

/// The files git knows (tracked and untracked, not ignored) that the work tree still has.
pub(super) fn repository_files(root: &Path) -> Result<Vec<String>, Stop> {
  let ran = run_tool(Command::new("git").args(["ls-files", "-z", "-co", "--exclude-standard"]).current_dir(root))?;
  if !ran.success {
    return Err(Stop::Tool(format!("git ls-files が失敗した:\n{}", ran.output)));
  }
  // 作業ツリーで消したが index に残っているファイルは、作業ツリーの状態に合わせて写さない。
  Ok(ran.output.split('\0').filter(|path| !path.is_empty() && root.join(path).exists()).map(str::to_owned).collect())
}

pub(super) fn copy_repository(root: &Path, files: &[String]) -> Result<Scratch, Stop> {
  let copy = Scratch::new("fraktory-mutate-model-")?;
  for path in files {
    let target = copy.0.join(path);
    if let Some(parent) = target.parent() {
      fs::create_dir_all(parent).map_err(|error| Stop::Tool(format!("{}: {error}", parent.display())))?;
    }
    fs::copy(root.join(path), &target).map_err(|error| Stop::Tool(format!("{path}: {error}")))?;
  }
  Ok(copy)
}
