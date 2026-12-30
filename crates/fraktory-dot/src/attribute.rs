use alloc::string::String;

/// One `name = "value"` pair. The escapes are resolved, and the name and the value are not interpreted.
pub(crate) struct Attribute {
  /// The line of the name.
  pub(crate) line: usize,
  pub(crate) name: String,
  pub(crate) value: String,
}
