/// A dependency definition found in the repository tree.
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
      | _ => None,
    }
  }

  const fn covered(self) -> bool {
    match self {
      | Self::CargoManifest { root, member } => root || member,
      | Self::LockOrPackage { root } => root,
      | Self::Shrinkwrap => false,
    }
  }

  /// Returns the index of the first definition that the root checks cannot inspect.
  #[must_use]
  pub const fn first_unsupported(tree: &[Self]) -> Option<usize> {
    let mut i = 0;
    while i < tree.len() {
      if !tree[i].covered() {
        return Some(i);
      }
      i += 1;
    }
    None
  }
}
