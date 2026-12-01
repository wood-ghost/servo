//! Library model for mime 0.3.17.
//! Specifications for the external `mime` library.
//!
//! Sub-modules:
//! - [`constants`] — named model values and trusted bindings for library constants
//! - [`evaluation`] — evaluation lemmas for the parent automaton's success and failure paths
//! - [`http_quoted_string`] — quoted-string scanner, automaton, and trace correspondence
//! - `mime` — the `MimeView` abstraction, API contracts (including parsing), and essence proofs
//! - `name` — the `Name` abstraction, contracts, and equality axioms
//! - [`parser`] — parsing requirements, parser models, and state-machine proofs
//! - [`parameters`] — the token/quoted parameter scanner and ordered accumulator
//! - [`utils`] — character predicates, whitespace handling, and sequence utilities
//!
//! External type specifications, `assume_specification` declarations, and
//! broadcast axioms are trusted boundaries, co-located with the API they model.
//! Parser correspondence and the existing equality-model fidelity gaps remain
//! separate specification obligations; organization does not discharge them.

pub mod constants;
pub mod evaluation;
pub mod http_quoted_string;
mod mime;
mod name;
pub mod parser;
pub mod parameters;
pub mod utils;

// Preserve the umbrella API used as SpecMime and by existing glob imports.
// Keep the implementation module `mime` private so it cannot shadow ::mime.
pub use self::constants::*;
pub use self::evaluation::*;
pub use self::http_quoted_string::*;
pub use self::mime::*;
pub use self::name::*;
pub use self::parser::*;
pub use self::utils::*;
