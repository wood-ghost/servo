//! Evaluation rule for clients that need more than the plain-MIME theorem.
//! The proof connects both success and failure to the original DSL run.
use super::mime::MimeView;
use super::parameters::{
    ParameterRead, Parameters, read_parameter, read_parameter_progress, read_parameters,
};
use super::parser::*;
use super::utils::{
    ascii_lowercase, collect_code_points, is_http_token_code_point, scan_end, scan_end_bounds,
};
use vstd::prelude::*;

verus! {

/// A scanner consumes exactly the prefix before its first nonmatching character.
pub broadcast proof fn lemma_collect_span(input: Seq<char>, pos: int, accept: spec_fn(char) -> bool)
    requires
        0 <= pos <= input.len(),
    ensures
        ({
            let end = scan_end(input, pos, accept);
            #[trigger] collect_code_points(input, pos, accept) == (input.subrange(pos, end), end)
        }),
{
    scan_end_bounds(input, pos, accept);
    collect_code_points_range(input, pos, scan_end(input, pos, accept), accept);
}

pub broadcast proof fn lemma_scan_literal_index(s: &str, i: int)
    ensures
        #![trigger evaluate_mime(s@), strslice_get_char(s, i)]
        strslice_get_char(s, i) == s@[i],
{
}

/// A literal '+' survives both slicing the subtype out of a longer header
/// and ASCII normalization. Materialize the witness for `index_of_last`.
pub broadcast proof fn lemma_scanned_plus(s: &str, i: int)
    requires
        strslice_get_char(s, i) == '+',
    ensures
        #![trigger evaluate_mime(s@), strslice_get_char(s, i)]
        ({
            let lo = collect_code_points(s@, 0, |c: char| c != '/').1 + 1;
            let (raw, hi) = collect_code_points(s@, lo, |c: char| c != ';');
            let sub = ascii_lowercase(raw);
            lo <= i < hi <= s@.len() ==> {
                &&& sub[i - lo] == '+'
                &&& sub.contains('+')
                &&& i > lo ==> mime_parse_subtype_and_suffix(sub).1.is_some()
            }
        }),
{
    lemma_collect_span(s@, 0, |c: char| c != '/');
    scan_end_bounds(s@, 0, |c: char| c != '/');
    let lo = collect_code_points(s@, 0, |c: char| c != '/').1 + 1;
    if lo <= s@.len() {
        lemma_collect_span(s@, lo, |c: char| c != ';');
        let (raw, hi) = collect_code_points(s@, lo, |c: char| c != ';');
        if lo <= i < hi <= s@.len() {
            assert(ascii_lowercase(raw)[i - lo] == '+');
            ascii_lowercase(raw).index_of_last_ensures('+');
        }
    }
}

/// Observe the run without selecting states or constructing a trace. The
/// error payload is abstract, as in the external `FromStr` contract.
pub open spec fn evaluate_mime(input: Seq<char>) -> Option<MimeView> {
    let (ty, slash) = collect_code_points(input, 0, |c: char| c != '/');
    let (sub, end) = collect_code_points(input, slash + 1, |c: char| c != ';');
    if ty.len() == 0 || slash >= input.len() || !ty.all(|c| is_http_token_code_point(c)) || (
    sub.len() == 0 && end < input.len()) || !sub.all(|c| is_http_token_code_point(c)) {
        None
    } else {
        let (subtype, suffix) = mime_parse_subtype_and_suffix(ascii_lowercase(sub));
        match read_parameters(input, end, Seq::empty(), None) {
            Some(params) => Some(MimeView { type_: ascii_lowercase(ty), subtype, suffix, params }),
            None => None,
        }
    }
}

proof fn loop_observation(pre: mime_parse_automaton::State)
    requires
        pre.invariant(),
        pre.state == MimeParseState::LoopHead,
    ensures
        ({
            let last = mime_parse_run(pre);
            match read_parameters(pre.input, pre.position, pre.parameters, pre.on_promotion) {
                Some(params) => last.state == MimeParseState::Done && last.type_ == pre.type_
                    && last.subtype == pre.subtype && last.parameters == params,
                None => last.state == MimeParseState::Failure,
            }
        }),
    decreases pre.input.len() - pre.position,
{
    hide(mime_parse_run);
    reveal(mime_parse_automaton::State::next);
    reveal(mime_parse_automaton::State::next_by);
    read_parameter_progress(pre.input, pre.position);
    let post = mime_parse_run_one_step(pre);
    if let ParameterRead::Entry(p) = read_parameter(pre.input, pre.position) {
        if p.next < pre.input.len() {
            loop_observation(post);
        }
    }
}

pub broadcast proof fn lemma_evaluate_mime(input: Seq<char>)
    ensures
        ({
            let s = #[trigger] mime_parse_final_state(input);
            match evaluate_mime(input) {
                Some(v) => s.state == MimeParseState::Done && mime_parse_done_view(s) == v,
                None => s.state == MimeParseState::Failure,
            }
        }),
{
    hide(mime_parse_run);
    hide(collect_code_points);
    reveal(mime_parse_automaton::State::next);
    reveal(mime_parse_automaton::State::next_by);
    let initial = mime_parse_automaton::take_step::initialize(input);
    mime_parse_initialize_properties(input, initial);
    let s = mime_parse_run_one_step(initial);
    let s = mime_parse_run_one_step(s);
    let s = mime_parse_run_one_step(s);
    let s = mime_parse_run_one_step(s);
    let s = mime_parse_run_one_step(s);
    let s = mime_parse_run_one_step(s);
    if s.state == MimeParseState::LoopHead {
        loop_observation(s);
    }
}

/// Opt in when reasoning about the contents of a concrete header (including
/// malformed headers). Plain classifiers can use the smaller plain-MIME group.
pub broadcast group mime_evaluation_lemmas {
    lemma_evaluate_mime,
    lemma_collect_span,
    scan_end_bounds,
    lemma_scan_literal_index,
    lemma_scanned_plus,
}

/// Compose a checked parameter scan with the head's two token spans. This lets
/// clients prove the head and tail independently, especially for long headers.
pub proof fn lemma_mime_head_at(input: Seq<char>, slash: int, end: int, params: Parameters)
    requires
        0 < slash < end <= input.len(),
        input[slash] == '/',
        end < input.len() ==> slash + 1 < end && input[end] == ';',
        forall|i: int|
            0 <= i < slash || slash < i < end ==> is_http_token_code_point(#[trigger] input[i]),
        read_parameters(input, end, seq![], None) == Some(params),
    ensures
        ({
            let last = mime_parse_final_state(input);
            let (subtype, suffix) = mime_parse_subtype_and_suffix(
                ascii_lowercase(input.subrange(slash + 1, end)),
            );
            &&& last.state == MimeParseState::Done
            &&& mime_parse_done_view(last) == (MimeView {
                type_: ascii_lowercase(input.subrange(0, slash)),
                subtype,
                suffix,
                params,
            })
        }),
{
    hide(collect_code_points);
    collect_code_points_range(input, 0, slash, |c: char| c != '/');
    collect_code_points_range(input, slash + 1, end, |c: char| c != ';');
    lemma_evaluate_mime(input);
}

} // verus!
