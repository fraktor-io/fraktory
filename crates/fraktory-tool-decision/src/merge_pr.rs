//! The merge decision of `scripts/takt/merge-pr.sh` (the merge step of the TAKT workflow `fraktory-merge`).
//!
//! [`decide`] looks at what has been observed about a pull request so far and either finishes with a [`Reason`]
//! (whose [`Outcome`] the script prints) or names the next thing to observe ([`Need`]). The caller observes it,
//! records it in [`Observations`], and asks again. Merging is an observation too, so [`decide`] alone decides
//! whether the caller may merge.
//!
//! [`RepositorySource`] reads `GH_REPO` before the first observation, to decide which repository the queries name.

mod auto_merge;
mod bucket;
mod check_state;
mod commit_id;
mod decide;
mod enqueue;
mod merge_queue;
mod need;
mod observations;
mod outcome;
mod plain_merge;
mod pull_request;
mod reason;
mod repository_malformation;
mod repository_source;
mod request;
mod required_check;
mod required_checks;
mod review_threads;
mod segment;
mod step;

pub use auto_merge::AutoMerge;
pub use bucket::Bucket;
pub use check_state::CheckState;
pub use commit_id::CommitId;
pub use decide::decide;
pub use decide::MAX_REVIEW_THREADS;
pub use enqueue::Enqueue;
pub use merge_queue::MergeQueue;
pub use need::Need;
pub use observations::Observations;
pub use outcome::Outcome;
pub use plain_merge::PlainMerge;
pub use pull_request::PullRequest;
pub use reason::Reason;
pub use repository_malformation::RepositoryMalformation;
pub use repository_source::RepositorySource;
pub use request::Request;
pub use required_check::RequiredCheck;
pub use required_checks::RequiredChecks;
pub use review_threads::ReviewThreads;
pub use segment::Segment;
pub use step::Step;
