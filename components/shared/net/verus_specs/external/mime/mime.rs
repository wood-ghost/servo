//! Type and operation specifications for mime 0.3.17.
//! `Mime` abstraction, external API contracts, and essence proofs.
//!
//! The external type/operation specifications and formatting axiom are trusted.
//! The pure view definitions and proof lemmas are grouped separately below.

use ::mime::{Mime, Name, Params};
use core::str::FromStr;
use vstd::prelude::*;
use vstd::std_specs::cmp::PartialEqSpec;
use vstd::std_specs::iter::IteratorSpec;

// use super::model::*;
// use super::constants::*; // Used by the commented-out literal-specific contract.
use super::name::name_identity;
use super::parser::{
    MimeParseState, mime_parse_done_view, mime_parse_final_state, mime_parse_requires,
};
use super::utils::ascii_lowercase;

verus! {

// api

// abstract Mime
// The Rust Mime type https://docs.rs/mime/0.3.17/src/mime/lib.rs.html#43
// pub struct Mime {
//     source: Source,
//     slash: usize,
//     plus: Option<usize>,
//     params: ParamSource,
// }
pub struct MimeView {
    pub type_: Seq<char>,
    // mime 0.3's subtype() excludes the separately stored structured suffix.
    // WHATWG's subtype includes both, joined by '+'.
    pub subtype: Seq<char>,
    pub suffix: Option<Seq<char>>,
    pub params: Seq<(Seq<char>, Seq<char>)>,
}

uninterp spec fn essence_components(mt: &Mime) -> (Seq<char>, Seq<char>, Option<Seq<char>>);

/// Parameter entries in the order returned by mime 0.3.17, including duplicates.
/// The text pairs in `MimeView` do not include `Name`'s comparison metadata.
pub uninterp spec fn parameter_entries<'a>(mt: &'a Mime) -> Seq<(Name<'a>, Name<'a>)>;

/// Project the very same entries used by params()/get_param(), rather than
/// postulating a correspondence between two independent parameter sequences.
#[verifier::opaque]
pub closed spec fn view(mt: &Mime) -> MimeView {
    let (type_, subtype, suffix) = essence_components(mt);
    MimeView { type_, subtype, suffix,
        params: parameter_entries(mt).map(|_, e: (Name, Name)| (name_identity(&e.0), name_identity(&e.1))) }
}

pub broadcast proof fn lemma_parameter_texts(mt: &Mime)
    ensures
        #![trigger parameter_entries(mt)]
        parameter_entries(mt).len() == view(mt).params.len(),
        forall|i: int| 0 <= i < parameter_entries(mt).len() ==> {
            let e = #[trigger] parameter_entries(mt)[i];
            view(mt).params[i] == (name_identity(&e.0), name_identity(&e.1))
        },
{ reveal(view); }

pub open spec fn parameter_name_matches(query: Seq<char>, name: Seq<char>) -> bool {
    &&& query.len() == name.len()
    &&& forall|i: int| #![trigger query[i], name[i]] 0 <= i < query.len() ==>
        ascii_lowercase(query)[i] == ascii_lowercase(name)[i]
}

/// Bridge string comparison to the stored parameter names, which all have
/// `Name::insensitive == true`. This does not claim that parameter values, or
/// arbitrary Names, compare without case. These external facts remain trusted.
pub open spec fn parameter_entries_well_formed<'a>(mt: &'a Mime) -> bool {
    let entries = parameter_entries(mt);
    &&& entries.len() <= usize::MAX
    &&& <&str as PartialEqSpec<Name<'a>>>::obeys_eq_spec()
    &&& forall|i: int, query: &str| #![auto] 0 <= i < entries.len() ==>
        <&str as PartialEqSpec<Name<'a>>>::eq_spec(&query, &entries[i].0)
            == parameter_name_matches(query@, name_identity(&entries[i].0))
}

pub open spec fn option_view(value: &Option<Mime>) -> Option<MimeView> {
    match value {
        Some(mt) => Some(view(mt)),
        None => None,
    }
}

// Mime
// pub uninterp spec fn mime_identity(mt: &Mime) -> MimeView;

// https://docs.rs/mime/latest/mime/struct.Mime.html#method.essence_str
pub open spec fn essence_str(mt: &Mime) -> Seq<char> {
    essence_str_view(&view(mt))
}
#[verifier::auto_reveal_strlit]
pub open spec fn essence_str_view(mt: &MimeView) -> Seq<char> {
    match(mt.suffix) {
        Some(suffix) => mt.type_ + "/"@ + mt.subtype + "+"@ + suffix,
        None => mt.type_ + "/"@ + mt.subtype,
    }
}

// Trusted external type and operation contracts.

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExMime(Mime);

// https://docs.rs/mime/latest/mime/struct.Params.html
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExParams<'a>(Params<'a>);

// --------------------
// PartialEq for Mime
// --------------------
pub assume_specification[ <Mime as core::cmp::PartialEq<Mime>>::eq ](left: &Mime, right: &Mime) -> (result: bool)
    ensures
        result == (view(left) == view(right)),
;

pub assume_specification[ <Mime as Clone>::clone ](mt: &Mime) -> (result: Mime)
    ensures
        view(&result) == view(mt),
;

// Struct Mime Methods
pub assume_specification<'a> [Mime::essence_str](mt: &'a Mime) -> (result: &'a str)
    ensures
        result@ == essence_str(mt),
;
// https://docs.rs/mime/0.3.17/src/mime/lib.rs.html#200-203
pub assume_specification<'a, N: PartialEq<Name<'a>>> [Mime::get_param::<N>](
    mt: &'a Mime,
    attr: N,
) -> (result: Option<Name<'a>>)
    ensures
        parameter_entries_well_formed(mt),
        parameter_entries(mt).len() == 0 ==> result.is_none(),
        // As in vstd's comparison-based APIs, a deterministic eq_spec is needed
        // to describe which entry an arbitrary user-defined comparator accepts.
        N::obeys_eq_spec() ==> {
            let entries = parameter_entries(mt);
            match result {
                Some(value) => exists|i: int| #![auto] {
                    &&& 0 <= i < entries.len()
                    &&& value == entries[i].1
                    &&& attr.eq_spec(&entries[i].0)
                    &&& forall|j: int| #![trigger entries[j]]
                        0 <= j < i ==> !attr.eq_spec(&entries[j].0)
                },
                None => forall|i: int| #![trigger entries[i]]
                    0 <= i < entries.len() ==> !attr.eq_spec(&entries[i].0),
            }
        },
;

// https://docs.rs/mime/0.3.17/src/mime/lib.rs.html#207-220
pub assume_specification<'a> [Mime::params](mt: &'a Mime) -> (result: Params<'a>)
    ensures
        parameter_entries_well_formed(mt),
        result.obeys_prophetic_iter_laws(),
        result.remaining() == parameter_entries(mt),
        // vstd dea854413 / PR #3330 replaced will_return_none with per-item
        // production flags. All entries are produced. Exhaustion additionally
        // uses finite remaining(), obeys_prophetic_iter_laws(), and next's rule:
        // each Some drops one entry; empty remaining returns None and stays empty.
        result.produces() == Seq::new(parameter_entries(mt).len(), |i: int| true),
        result.decrease() == Some(parameter_entries(mt).len()),
;

pub assume_specification<'a> [Mime::subtype] (mt: &'a Mime) -> (result: Name<'a>)
    ensures
        name_identity(&result) == view(mt).subtype,
;

pub assume_specification<'a> [Mime::suffix] (mt: &'a Mime) -> (result: Option<Name<'a>>)
    ensures
        match result {
            // Some(name) => suffix_name(mt) == Some(name_text(name)),
            Some(name) => view(mt).suffix == Some(name_identity(&name)),
            None => view(mt).suffix.is_none(),
        },
;

pub assume_specification<'a> [Mime::type_] (mt: &'a Mime) -> (result: Name<'a>)
    ensures
        name_identity(&result) == view(mt).type_,
;

// --------------------
// Parsing Interface
// --------------------
#[verifier::external_trait_specification]
#[verifier::external_trait_extension(FromStrSpec via FromStrSpecImpl)]
pub trait ExFromStr: Sized {
    type ExternalTraitSpecificationFor: FromStr;
    type Err;

    spec fn from_str_requires(i: Seq<char>) -> bool;
    spec fn from_str_ensures(i: Seq<char>, r: Result<Self, Self::Err>) -> bool;
    spec fn from_str_spec(input: Seq<char>) -> Result<Self, Self::Err>;

    fn from_str(s: &str) -> (r: Result<Self, Self::Err>)
        requires
            Self::from_str_requires(s@),
        ensures
            Self::from_str_ensures(s@, r)
    ;
}

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExFromStrError(::mime::FromStrError);

impl FromStrSpecImpl for Mime {
    open spec fn from_str_requires(input: Seq<char>) -> bool {
        mime_parse_requires(input)
    }

    open spec fn from_str_ensures(
        input: Seq<char>,
        result: Result<Mime, <Mime as FromStr>::Err>,
    ) -> bool {
        // Successful parsing does not imply essence == input: case and parameters can differ.
        // The external call is related to the parser's terminal outcome. Error
        // payloads remain abstract, and a nonterminal state is not a parse failure.
        let final_state = mime_parse_final_state(input);
        match (final_state.state, result) {
            (MimeParseState::Done, Ok(mt)) => view(&mt) == mime_parse_done_view(final_state),
            (MimeParseState::Failure, Err(_)) => true,
            _ => false,
        }
    }

    /// A native-valued representative of the existing FromStr result relation.
    /// Properties of this choice require a result satisfying that relation; the
    /// lemma below uses such a witness without assuming global representability.
    open spec fn from_str_spec(input: Seq<char>) -> Result<Mime, <Mime as FromStr>::Err> {
        choose|result: Result<Mime, <Mime as FromStr>::Err>|
            <Mime as FromStrSpec>::from_str_ensures(input, result)
    }
}

/// An existing contract result witnesses that the spec choice is valid.
/// Successful results agree through MimeView; error payloads remain abstract.
pub broadcast proof fn lemma_spec_from_str_matches_result(
    input: Seq<char>,
    actual: Result<Mime, <Mime as FromStr>::Err>,
)
    requires
        <Mime as FromStrSpec>::from_str_ensures(input, actual),
    ensures
        #![trigger <Mime as FromStrSpec>::from_str_ensures(input, actual), <Mime as FromStrSpec>::from_str_spec(input)]
        <Mime as FromStrSpec>::from_str_ensures(input, <Mime as FromStrSpec>::from_str_spec(input)),
        match (actual, <Mime as FromStrSpec>::from_str_spec(input)) {
            (Ok(native), Ok(modeled)) => view(&native) == view(&modeled),
            (Err(_), Err(_)) => true,
            _ => false,
        },
{}

// --------------------
// str::parse for Mime
// --------------------
pub assume_specification<F: FromStr>[ str::parse::<F> ](s: &str) -> (
    result: Result<F, <F as FromStr>::Err>
)
    requires
        call_requires(<F as FromStr>::from_str, (s,)),
    ensures
        call_ensures( <F as FromStr>::from_str, (s,), result),
;

// Proof lemmas over the abstract view.

/// Activate sequence-based essence lemmas for existing character-sequence views.
/// Matching View terms preserves the old string-view trigger behavior without
/// instantiating the lemmas for every intermediate sequence length or index.
pub broadcast proof fn lemma_essence_view_trigger<T: View<V = Seq<char>> + ?Sized>(
    mt: &Mime,
    text: &T,
)
    ensures
        #![trigger essence_str(mt), text@]
        vstd::pervasive::trigger(text@),
{}

/// Reconstruct the full essence from the type, base subtype, and optional suffix.
pub broadcast proof fn lemma_essence_str(mt: &Mime, expected: Seq<char>)
    requires
        expected.len() == view(mt).type_.len() + 1 + view(mt).subtype.len()
            + match view(mt).suffix {
                Some(suffix) => 1 + suffix.len(),
                None => 0,
            },
        forall|i: int| 0 <= i < expected.len() ==> #[trigger] expected[i] ==
            if i < view(mt).type_.len() {
                view(mt).type_[i]
            } else if i == view(mt).type_.len() {
                '/'
            } else if i < view(mt).type_.len() + 1 + view(mt).subtype.len() {
                view(mt).subtype[i - view(mt).type_.len() - 1]
            } else if i == view(mt).type_.len() + 1 + view(mt).subtype.len() {
                '+'
            } else {
                view(mt).suffix->Some_0[i - view(mt).type_.len() - 2 - view(mt).subtype.len()]
            },
    ensures
        #![trigger essence_str(mt), vstd::pervasive::trigger(expected)]
        essence_str(mt) =~= expected,
{
    assert(essence_str(mt) =~= expected);
}

pub broadcast group mime_essence_str_lemmas {
    lemma_essence_view_trigger,
    lemma_essence_str,
}

} // verus!
