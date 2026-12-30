/// Why a line of a commit message is rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
  /// The subject does not have the form `<type>(<scope>)!: <description>`, where the scope and `!` are optional.
  NotConventional,
  /// The subject has the form of a Conventional Commit, but its type is not in the list.
  UnknownType,
  /// The line holds a Japanese character and is not a valid Lean exemption declaration.
  Japanese,
  /// The line holds a co-author trailer.
  CoAuthor,
  /// The line holds the signature of an AI tool.
  AiSignature,
}
