use core::fmt;

use super::{bytes::equal, handler::BuiltInHandlerType, ParseShapeError};

const MDIAMOND: &[u8] = b"Mdiamond";
const MSQUARE: &[u8] = b"Msquare";
const BOX: &[u8] = b"box";
const HEXAGON: &[u8] = b"hexagon";
const DIAMOND: &[u8] = b"diamond";
const COMPONENT: &[u8] = b"component";
const TRIPLEOCTAGON: &[u8] = b"tripleoctagon";
const PARALLELOGRAM: &[u8] = b"parallelogram";
const HOUSE: &[u8] = b"house";

/// The shape of a node (specification section 2.8).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Shape {
  /// `Mdiamond`. The start node.
  Mdiamond,
  /// `Msquare`. The exit node.
  Msquare,
  /// `box`.
  Box,
  /// `hexagon`.
  Hexagon,
  /// `diamond`.
  Diamond,
  /// `component`.
  Component,
  /// `tripleoctagon`.
  Tripleoctagon,
  /// `parallelogram`.
  Parallelogram,
  /// `house`.
  House,
}

impl Shape {
  /// Gets the shape from its spelling in the specification. The match is exact: it rejects a different letter case and
  /// leading or trailing spaces.
  ///
  /// # Errors
  ///
  /// Returns [`ParseShapeError::Empty`] for an empty string, and [`ParseShapeError::UnlistedName`] for a string that is
  /// not in the name table.
  pub const fn parse(text: &str) -> Result<Self, ParseShapeError> {
    Self::parse_bytes(text.as_bytes())
  }

  /// Parses the specification spelling from raw bytes. The match is exact.
  ///
  /// # Errors
  ///
  /// Returns [`ParseShapeError::Empty`] for an empty slice, and [`ParseShapeError::UnlistedName`] for bytes that are not
  /// in the name table.
  pub const fn parse_bytes(bytes: &[u8]) -> Result<Self, ParseShapeError> {
    if bytes.is_empty() {
      return Err(ParseShapeError::Empty);
    }
    if equal(bytes, MDIAMOND) {
      Ok(Self::Mdiamond)
    } else if equal(bytes, MSQUARE) {
      Ok(Self::Msquare)
    } else if equal(bytes, BOX) {
      Ok(Self::Box)
    } else if equal(bytes, HEXAGON) {
      Ok(Self::Hexagon)
    } else if equal(bytes, DIAMOND) {
      Ok(Self::Diamond)
    } else if equal(bytes, COMPONENT) {
      Ok(Self::Component)
    } else if equal(bytes, TRIPLEOCTAGON) {
      Ok(Self::Tripleoctagon)
    } else if equal(bytes, PARALLELOGRAM) {
      Ok(Self::Parallelogram)
    } else if equal(bytes, HOUSE) {
      Ok(Self::House)
    } else {
      Err(ParseShapeError::UnlistedName)
    }
  }

  /// The built-in handler that processes a node of this shape (the mapping in specification section 2.8).
  #[must_use]
  pub const fn handler_type(self) -> BuiltInHandlerType {
    match self {
      | Self::Mdiamond => BuiltInHandlerType::Start,
      | Self::Msquare => BuiltInHandlerType::Exit,
      | Self::Box => BuiltInHandlerType::Codergen,
      | Self::Hexagon => BuiltInHandlerType::WaitHuman,
      | Self::Diamond => BuiltInHandlerType::Conditional,
      | Self::Component => BuiltInHandlerType::Parallel,
      | Self::Tripleoctagon => BuiltInHandlerType::ParallelFanIn,
      | Self::Parallelogram => BuiltInHandlerType::Tool,
      | Self::House => BuiltInHandlerType::StackManagerLoop,
    }
  }

  /// Returns the canonical specification spelling as a byte slice.
  #[must_use]
  pub const fn as_bytes(self) -> &'static [u8] {
    match self {
      | Self::Mdiamond => MDIAMOND,
      | Self::Msquare => MSQUARE,
      | Self::Box => BOX,
      | Self::Hexagon => HEXAGON,
      | Self::Diamond => DIAMOND,
      | Self::Component => COMPONENT,
      | Self::Tripleoctagon => TRIPLEOCTAGON,
      | Self::Parallelogram => PARALLELOGRAM,
      | Self::House => HOUSE,
    }
  }

  /// Returns the canonical specification spelling as a string slice.
  #[must_use]
  pub const fn as_str(self) -> &'static str {
    match self {
      | Self::Mdiamond => "Mdiamond",
      | Self::Msquare => "Msquare",
      | Self::Box => "box",
      | Self::Hexagon => "hexagon",
      | Self::Diamond => "diamond",
      | Self::Component => "component",
      | Self::Tripleoctagon => "tripleoctagon",
      | Self::Parallelogram => "parallelogram",
      | Self::House => "house",
    }
  }
}

impl fmt::Display for Shape {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str(self.as_str())
  }
}
// [impl->req~attractor-shape-names~1]
// [impl->req~attractor-shape-handler-type~1]
