/// A dependency definition or license allowlist found in the repository tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Definition {
  /// A Cargo manifest and its membership in the root workspace.
  CargoManifest {
    /// Whether this is the root manifest, possibly a virtual workspace.
    root: bool,
    /// Whether Cargo reports the package as a workspace member.
    member: bool,
  },
  /// A Cargo or npm lockfile or an npm package manifest.
  LockOrPackage {
    /// Whether this file is at the repository root.
    root: bool,
  },
  /// An npm shrinkwrap, which can take precedence over the lockfile.
  Shrinkwrap,
  /// A lockfile of another npm client, which the npm check does not read.
  ForeignLock,
  /// An allowlist at the repository root, which the checks read as their policy.
  Policy,
}

impl Definition {
  /// Classifies a repository-relative git path using Cargo's workspace membership.
  #[must_use]
  pub fn from_path(path: &[u8], member: bool) -> Option<Self> {
    let (root, name) = match path.iter().rposition(|&byte| byte == b'/') {
      | Some(i) => (false, &path[i + 1..]),
      | None => (true, path),
    };
    match name {
      | b"Cargo.toml" => Some(Self::CargoManifest { root, member }),
      | b"package.json" | b"package-lock.json" | b"Cargo.lock" => Some(Self::LockOrPackage { root }),
      | b"npm-shrinkwrap.json" => Some(Self::Shrinkwrap),
      | b"yarn.lock" | b"pnpm-lock.yaml" | b"bun.lock" | b"deno.lock" => Some(Self::ForeignLock),
      | b"deny.toml" | b"npm-licenses.toml" if root => Some(Self::Policy),
      | _ => None,
    }
  }

  pub(super) const fn covered(self) -> bool {
    match self {
      | Self::CargoManifest { root, member } => root || member,
      | Self::LockOrPackage { root } => root,
      | Self::Shrinkwrap | Self::ForeignLock => false,
      | Self::Policy => true,
    }
  }
}
