//! Which repository the merge step queries.
//!
//! [`RepositorySource`] reads `GH_REPO`. Its owner and name are [`Segment`]s of the value, and a value that names no
//! repository the merge step can query is a [`RepositoryMalformation`].

mod repository_malformation;
mod repository_source;
mod segment;

pub use repository_malformation::RepositoryMalformation;
pub use repository_source::RepositorySource;
pub use segment::Segment;
