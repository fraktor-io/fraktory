//! Acceptance and rejection, the handler mapping of section 2.8, and the properties of `parse` and `Display` for
//! `Shape`.

use crate::byte_inputs::{any_byte_input, invalid_utf8_bytes};
use crate::name_mutation::mutated_name;
use fraktory_domain::attractor::handler::BuiltInHandlerType;
use fraktory_domain::attractor::{ParseShapeError, Shape};
use proptest::prelude::*;

const NAMES: [&str; 9] =
  ["Mdiamond", "Msquare", "box", "hexagon", "diamond", "component", "tripleoctagon", "parallelogram", "house"];

const SHAPES_BY_NAME: [(&str, Shape); 9] = [
  ("Mdiamond", Shape::Mdiamond),
  ("Msquare", Shape::Msquare),
  ("box", Shape::Box),
  ("hexagon", Shape::Hexagon),
  ("diamond", Shape::Diamond),
  ("component", Shape::Component),
  ("tripleoctagon", Shape::Tripleoctagon),
  ("parallelogram", Shape::Parallelogram),
  ("house", Shape::House),
];

fn any_shape() -> impl Strategy<Value = Shape> {
  prop_oneof![
    Just(Shape::Mdiamond),
    Just(Shape::Msquare),
    Just(Shape::Box),
    Just(Shape::Hexagon),
    Just(Shape::Diamond),
    Just(Shape::Component),
    Just(Shape::Tripleoctagon),
    Just(Shape::Parallelogram),
    Just(Shape::House),
  ]
}

// [utest->req~attractor-shape-names~1]
#[test]
fn each_spec_name_parses_to_its_shape() {
  for (name, shape) in SHAPES_BY_NAME {
    assert_eq!(Shape::parse(name), Ok(shape), "{name}");
  }
}

#[test]
fn empty_text_is_rejected_as_empty() {
  assert_eq!(Shape::parse(""), Err(ParseShapeError::Empty));
}

// [utest->req~attractor-shape-names~1]
#[test]
fn unknown_names_and_variations_are_rejected_as_unlisted() {
  for text in ["ellipse", "circle", "Box", "mdiamond", " box", "box\n", "boxx"] {
    assert_eq!(Shape::parse(text), Err(ParseShapeError::UnlistedName), "{text:?}");
  }
}

// [utest->req~attractor-shape-handler-type~1]
#[test]
fn handler_type_follows_spec_section_2_8() {
  let expected = [
    (Shape::Mdiamond, BuiltInHandlerType::Start),
    (Shape::Msquare, BuiltInHandlerType::Exit),
    (Shape::Box, BuiltInHandlerType::Codergen),
    (Shape::Hexagon, BuiltInHandlerType::WaitHuman),
    (Shape::Diamond, BuiltInHandlerType::Conditional),
    (Shape::Component, BuiltInHandlerType::Parallel),
    (Shape::Tripleoctagon, BuiltInHandlerType::ParallelFanIn),
    (Shape::Parallelogram, BuiltInHandlerType::Tool),
    (Shape::House, BuiltInHandlerType::StackManagerLoop),
  ];
  for (shape, handler) in expected {
    assert_eq!(shape.handler_type(), handler, "{shape:?}");
  }
}

proptest! {
  #[test]
  fn display_round_trips_through_parse(shape in any_shape()) {
    prop_assert_eq!(Shape::parse(&shape.to_string()), Ok(shape));
  }

  // [utest->req~attractor-shape-names~1]
  #[test]
  fn only_names_in_the_table_are_accepted(
    text in prop_oneof![any::<String>(), proptest::sample::select(NAMES.to_vec()).prop_map(String::from), mutated_name(&NAMES)],
  ) {
    match Shape::parse(&text) {
      | Ok(shape) => prop_assert_eq!(shape.to_string(), text),
      | Err(_) => prop_assert!(!NAMES.contains(&text.as_str()), "表の名前 {:?} が拒否された", text),
    }
  }

  #[test]
  fn name_broken_in_one_place_is_rejected_as_unlisted(text in mutated_name(&NAMES)) {
    prop_assert_eq!(Shape::parse(&text), Err(ParseShapeError::UnlistedName));
  }

  #[test]
  fn parse_does_not_panic_on_any_text(text in any::<String>()) {
    let _ = Shape::parse(&text);
  }

  // [utest->req~attractor-shape-names~1]
  #[test]
  fn parse_bytes_matches_parse_on_any_utf8_text(
    text in prop_oneof![
      Just(String::new()),
      any::<String>(),
      proptest::sample::select(NAMES.to_vec()).prop_map(String::from),
      mutated_name(&NAMES),
    ],
  ) {
    prop_assert_eq!(Shape::parse_bytes(text.as_bytes()), Shape::parse(&text));
  }

  // [utest->req~attractor-shape-names~1]
  #[test]
  fn parse_bytes_does_not_panic_on_any_bytes(bytes in any_byte_input(&NAMES)) {
    let parsed = Shape::parse_bytes(&bytes);
    if bytes.is_empty() {
      prop_assert_eq!(parsed, Err(ParseShapeError::Empty));
    } else if let Ok(shape) = parsed {
      prop_assert_eq!(shape.as_bytes(), bytes.as_slice());
    }
  }

  // [utest->req~attractor-shape-names~1]
  #[test]
  fn parse_bytes_rejects_non_utf8_bytes(bytes in invalid_utf8_bytes(&NAMES)) {
    prop_assert_eq!(Shape::parse_bytes(&bytes), Err(ParseShapeError::UnlistedName));
  }

  // [utest->req~attractor-shape-names~1]
  #[test]
  fn as_bytes_as_str_and_display_round_trip(shape in any_shape()) {
    prop_assert_eq!(shape.as_bytes(), shape.as_str().as_bytes());
    prop_assert_eq!(shape.to_string(), shape.as_str());
    prop_assert_eq!(Shape::parse_bytes(shape.as_bytes()), Ok(shape));
    prop_assert_eq!(Shape::parse_bytes(shape.as_str().as_bytes()), Ok(shape));
    prop_assert_eq!(Shape::parse_bytes(shape.to_string().as_bytes()), Ok(shape));
    prop_assert_eq!(Shape::parse(shape.as_str()), Ok(shape));
  }
}

// [utest->req~attractor-shape-names~1]
#[test]
fn parse_bytes_and_as_bytes_and_as_str_match_spec_table() {
  for (name, shape) in SHAPES_BY_NAME {
    assert_eq!(shape.as_str(), name);
    assert_eq!(shape.as_bytes(), name.as_bytes());
    assert_eq!(Shape::parse_bytes(shape.as_bytes()), Ok(shape));
  }
  assert_eq!(Shape::parse_bytes(b""), Err(ParseShapeError::Empty));
  assert_eq!(Shape::parse_bytes(b"Box"), Err(ParseShapeError::UnlistedName));
  assert_eq!(Shape::parse_bytes(&[0xff, 0xfe]), Err(ParseShapeError::UnlistedName));
}
