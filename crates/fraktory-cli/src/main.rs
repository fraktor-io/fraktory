//! Inspect a DOT pipeline in file order.
#![deny(missing_docs)]
#![cfg_attr(test, allow(clippy::unwrap_used, clippy::expect_used, clippy::disallowed_types, clippy::redundant_clone,))]
#![deny(rustdoc::broken_intra_doc_links)]
#![deny(unsafe_op_in_unsafe_fn)]
#![deny(clippy::missing_errors_doc)]
#![deny(clippy::missing_panics_doc)]
#![deny(clippy::missing_safety_doc)]
#![cfg_attr(not(test), deny(clippy::redundant_clone))]
#![deny(clippy::redundant_field_names)]
#![deny(clippy::redundant_pattern)]
#![deny(clippy::redundant_static_lifetimes)]
#![deny(clippy::unnecessary_to_owned)]
#![deny(clippy::unnecessary_struct_initialization)]
#![deny(clippy::needless_borrow)]
#![deny(clippy::needless_pass_by_value)]
#![deny(clippy::manual_ok_or)]
#![deny(clippy::manual_map)]
#![deny(clippy::manual_let_else)]
#![deny(clippy::manual_strip)]
#![deny(clippy::unused_async)]
#![deny(clippy::unused_self)]
#![deny(clippy::unnecessary_wraps)]
#![deny(clippy::unreachable)]
#![deny(clippy::empty_enums)]
#![deny(clippy::no_effect)]
#![deny(dropping_copy_types)]
#![cfg_attr(not(test), deny(clippy::unwrap_used))]
#![cfg_attr(not(test), deny(clippy::expect_used))]
#![deny(clippy::todo)]
#![deny(clippy::unimplemented)]
#![deny(clippy::dbg_macro)]
#![deny(clippy::missing_const_for_fn)]
#![deny(clippy::must_use_candidate)]
#![deny(clippy::trivially_copy_pass_by_ref)]
#![deny(clippy::clone_on_copy)]
#![deny(clippy::len_without_is_empty)]
#![deny(clippy::wrong_self_convention)]
#![deny(clippy::from_over_into)]
#![deny(clippy::eq_op)]
#![deny(clippy::bool_comparison)]
#![deny(clippy::needless_bool)]
#![deny(clippy::match_like_matches_macro)]
#![deny(clippy::manual_assert)]
#![deny(clippy::naive_bytecount)]
#![deny(clippy::if_same_then_else)]
#![deny(clippy::cmp_null)]
#![deny(unreachable_pub)]

use std::{
  env, fs,
  io::{self, Write},
  process::ExitCode,
};

use fraktory_domain::attractor::{ParseNodeIdError, ParseShapeError, Pipeline};
use fraktory_dot::{ParsedGraph, ReadErrorReason};

fn main() -> ExitCode {
  let mut args = env::args_os().skip(1);
  let path = match (args.next(), args.next(), args.next()) {
    | (Some(command), Some(path), None) if command == "inspect" => path,
    | _ => {
      eprintln!("usage: fraktory inspect <path>");
      return ExitCode::from(2);
    },
  };
  let source = match fs::read(&path) {
    | Ok(source) => source,
    | Err(error) => {
      eprintln!("{}: {error}", path.to_string_lossy());
      return ExitCode::FAILURE;
    },
  };
  let parsed = match ParsedGraph::parse(&source) {
    | Ok(parsed) => parsed,
    | Err(error) => {
      eprintln!("line {}: {}", error.line(), reason(error.reason()));
      return ExitCode::FAILURE;
    },
  };
  let nodes = parsed.nodes().iter().map(|n| n.node().clone()).collect();
  let edges = parsed.edges().iter().map(|e| e.edge().clone()).collect();
  let pipeline = match Pipeline::new(nodes, edges) {
    | Ok(pipeline) => pipeline,
    | Err(errors) => {
      for error in errors {
        eprintln!("error[{}]: {error}", error.rule());
      }
      return ExitCode::FAILURE;
    },
  };
  if let Err(error) = display(&pipeline, &mut io::stdout().lock()) {
    eprintln!("stdout: {error}");
    return ExitCode::FAILURE;
  }
  ExitCode::SUCCESS
}

fn display(pipeline: &Pipeline, out: &mut impl Write) -> io::Result<()> {
  let graph = pipeline.graph();
  for node in graph.nodes() {
    write!(out, "{} handler=", node.id())?;
    escaped(out, &node.handler().to_string())?;
    write!(out, " outgoing=[")?;
    for (index, edge) in graph.edges().iter().filter(|edge| edge.from() == node.id()).enumerate() {
      if index > 0 {
        write!(out, ", ")?;
      }
      write!(out, "{}", edge.to())?;
      if let Some(label) = edge.label() {
        write!(out, " \"")?;
        escaped(out, label.as_str())?;
        write!(out, "\"")?;
      }
    }
    writeln!(out, "]")?;
  }
  out.flush()
}

fn escaped(out: &mut impl Write, text: &str) -> io::Result<()> {
  for ch in text.chars() {
    match ch {
      | '\\' => write!(out, "\\\\")?,
      | '"' => write!(out, "\\\"")?,
      | '\n' => write!(out, "\\n")?,
      | '\r' => write!(out, "\\r")?,
      | '\t' => write!(out, "\\t")?,
      | ch if ch.is_control() => write!(out, "{}", ch.escape_unicode())?,
      | ch => write!(out, "{ch}")?,
    }
  }
  Ok(())
}

fn reason(reason: &ReadErrorReason) -> String {
  match reason {
    | ReadErrorReason::UndirectedGraph => "expected digraph, found graph",
    | ReadErrorReason::StrictGraph => "strict graphs are unsupported",
    | ReadErrorReason::MultipleGraphs => "expected only one graph",
    | ReadErrorReason::UndirectedEdge => "use -> instead of --",
    | ReadErrorReason::Subgraph => "subgraphs are unsupported",
    | ReadErrorReason::DefaultBlock => "node and edge defaults are unsupported",
    | ReadErrorReason::GraphAttribute => "graph attributes are unsupported",
    | ReadErrorReason::ChainedEdge => "split chained edges into separate statements",
    | ReadErrorReason::UnquotedValue => "attribute values must be quoted",
    | ReadErrorReason::HtmlLabel => "HTML labels are unsupported",
    | ReadErrorReason::UnterminatedComment => "unterminated block comment",
    | ReadErrorReason::UnterminatedString => "unterminated string",
    | ReadErrorReason::InvalidEscape => "invalid escape in string",
    | ReadErrorReason::InvalidUtf8 => "invalid UTF-8 in string",
    | ReadErrorReason::UnexpectedCharacter => "unexpected character",
    | ReadErrorReason::UnexpectedToken => "unexpected token",
    | ReadErrorReason::UnexpectedEnd => "unexpected end of file",
    | ReadErrorReason::ReservedWord => "reserved word used as a name",
    | ReadErrorReason::InvalidGraphName => "invalid graph name",
    | ReadErrorReason::InvalidNodeId(ParseNodeIdError::Empty) => "empty node identifier",
    | ReadErrorReason::InvalidNodeId(ParseNodeIdError::InvalidStart) => "invalid first character in node identifier",
    | ReadErrorReason::InvalidNodeId(ParseNodeIdError::InvalidCharacter { index }) => {
      return format!("invalid character at index {index} in node identifier");
    },
    | ReadErrorReason::MissingComma => "missing comma between attributes",
    | ReadErrorReason::UnsupportedAttribute { name } => return format!("unsupported attribute {name}"),
    | ReadErrorReason::DuplicateAttribute { name } => return format!("duplicate attribute {name}"),
    | ReadErrorReason::InvalidShape(ParseShapeError::Empty) => "empty shape name",
    | ReadErrorReason::InvalidShape(ParseShapeError::UnlistedName) => "unknown shape name",
  }
  .to_owned()
}
