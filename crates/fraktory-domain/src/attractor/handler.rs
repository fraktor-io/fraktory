//! The handler types that a node names: the built-in ones of the specification and the custom ones.
//!
//! [`BuiltInHandlerType`] is a handler type that the specification defines, and [`CustomHandlerType`] is any other
//! non-empty name. Each has its own parse error.

mod built_in_handler_type;
mod custom_handler_type;
mod handler_type;
mod parse_built_in_handler_type_error;
mod parse_custom_handler_type_error;
mod parse_handler_type_error;

pub use built_in_handler_type::BuiltInHandlerType;
pub use custom_handler_type::CustomHandlerType;
pub use handler_type::HandlerType;
pub use parse_built_in_handler_type_error::ParseBuiltInHandlerTypeError;
pub use parse_custom_handler_type_error::ParseCustomHandlerTypeError;
pub use parse_handler_type_error::ParseHandlerTypeError;
