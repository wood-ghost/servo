//! Parsing model for mime 0.3.17.
//! MIME parser model and specifications.
//!
//! The external FromStr/str::parse contracts are declared in `mime.rs`.
//! Quoted-string collection and its proofs are defined in `http_quoted_string.rs`.
//! The automata and their proofs supply models; their general correspondence
//! with the external parser remains an explicit TODO.
//! Parent-parser execution follows the state-machine transitions, with a proved
//! terminating run and completed-trace witness.

use verus_state_machines_macros::{case_on_next, state_machine};
use vstd::prelude::*;

use super::parameters::{ParameterRead, Parameters, append_parameter, read_parameter, read_parameter_progress};
use super::mime::{MimeView, essence_str_view};
use super::utils::{
    ascii_lowercase, collect_code_points, is_http_token_code_point,
};

verus! {

// Currently no input requirements are checked.
// TODO: Add further requirements later.
pub open spec fn mime_parse_requires(input: Seq<char>) -> bool {
    true
}

// Parser-contract structure:
// input -> completed mime_parse_automaton state -> Done/MimeView or Failure.
//
// The runner below selects states through the generated initialize and next relations.
// mime_parse_final_state_properties proves that it reaches a terminal state along
// a completed trace. No arbitrary terminal state or fixed fuel limit is assumed.
#[verifier::opaque]
pub open spec fn mime_parse_final_state(input: Seq<char>) -> mime_parse_automaton::State {
    // Reuse the DSL's initialization relation as the single source of field values.
    // The generated initializer supplies a witness. mime_parse_initialize_properties
    // proves that every state satisfying the relation gives this same run.
    let initial = choose|state: mime_parse_automaton::State|
        mime_parse_automaton::State::initialize(state, input);
    mime_parse_run(initial)
}

// Split the state's collected subtype according to mime 0.3.17's rules:
// https://docs.rs/mime/0.3.17/src/mime/parse.rs.html#137-155
// For example, "svg+xml" becomes ("svg", Some("xml")); "html" has no suffix.
// Only the last non-leading '+' is a separator. A trailing '+' gives Some(empty),
// while a leading '+' alone stays in the subtype. Normalization is done by the parent.
pub open spec fn mime_parse_subtype_and_suffix(
    subtype: Seq<char>,
) -> (Seq<char>, Option<Seq<char>>) {
    match subtype.index_of_last('+') {
        Some(index) if index > 0 => (
            subtype.subrange(0, index),
            Some(subtype.subrange(index + 1, subtype.len() as int)),
        ),
        _ => (subtype, None),
    }
}

// Project a successful state into the shared view. Parameters are already an
// ordered sequence; an empty sequence represents a successful parse with no parameters.
pub open spec fn mime_parse_done_view(final_state: mime_parse_automaton::State) -> MimeView
    recommends final_state.state == MimeParseState::Done,
{
    let (subtype, suffix) = mime_parse_subtype_and_suffix(final_state.subtype);
    MimeView {
        type_: final_state.type_,
        subtype,
        suffix,
        params: final_state.parameters,
    }
}

// A parameter-free MIME string: nonempty HTTP-token components separated by one
// slash, with no surrounding whitespace. This is a syntactic success criterion,
// not a restriction on the external parsing contract or on the automaton.
pub open spec fn mime_parse_plain_input(input: Seq<char>) -> bool {
    let slash = input.index_of('/');
    &&& input.contains('/')
    &&& 0 < slash < input.len() - 1
    &&& forall|i: int| #![auto] 0 <= i < input.len() && i != slash
        ==> is_http_token_code_point(input[i])
}

pub open spec fn mime_parse_plain_view(input: Seq<char>) -> MimeView
    recommends mime_parse_plain_input(input),
{
    let slash = input.index_of('/');
    let type_ = ascii_lowercase(input.subrange(0, slash));
    let full_subtype = ascii_lowercase(input.subrange(slash + 1, input.len() as int));
    let (subtype, suffix) = mime_parse_subtype_and_suffix(full_subtype);
    MimeView { type_, subtype, suffix, params: Seq::empty() }
}

pub ghost enum MimeParseState {
    Init,
    TypeCollected,
    AwaitingSubtype,
    SubtypeCollected,
    SubtypeValidated,
    AwaitingParameters,
    LoopHead,
    Done,
    Failure,
}

// Library semantics: https://docs.rs/mime/0.3.17/src/mime/parse.rs.html#111-305
// Step numbers on the head scanner refer to the related WHATWG algorithm.
state_machine! {
    mime_parse_automaton {
        fields {
            pub input: Seq<char>,
            pub type_: Seq<char>,
            pub subtype: Seq<char>,
            pub parameters: Parameters,
            pub on_promotion: Option<Seq<char>>,
            pub position: int,
            pub state: MimeParseState,
        }

        init! {
            initialize(input: Seq<char>) {
                init input = input;
                init type_ = Seq::empty();
                init subtype = Seq::empty();
                init parameters = Seq::empty();
                init on_promotion = None;
                init position = 0;
                init state = MimeParseState::Init;
            }
        }

        // Unlike WHATWG step 1, mime 0.3.17 reads the original input without trimming.
        // 2. Let position be a position variable for input, initially pointing at the start of input.
        // 3. Let type be the result of collecting a sequence of code points that are not U+002F (/) from input, given position.
        transition! {
            collect_type() {
                require(pre.state == MimeParseState::Init);

                let (type_, position) = collect_code_points(
                    pre.input, 
                    0, 
                    |c: char| c != '\u{002F}'
                );

                update type_ = type_;
                update position = position;
                update state = MimeParseState::TypeCollected;
            }
        }

        transition! {
            validate_type_and_skip_slash() {
                require(pre.state == MimeParseState::TypeCollected);

                let valid_type = pre.type_.len() > 0 
                    && (forall|i: int| #![auto] 0 <= i < pre.type_.len()
                        ==> is_http_token_code_point(pre.type_[i]));

                // 4. If type is the empty string or does not solely contain HTTP token code points, then return failure.
                if !valid_type {
                    update state = MimeParseState::Failure;
                // 5. If position is past the end of input, then return failure. 
                } else if pre.position >= pre.input.len() {
                    update state = MimeParseState::Failure;
                } else {
                    // 6. Advance position by 1. (This skips past U+002F (/).)
                    update position = pre.position + 1;
                    update state = MimeParseState::AwaitingSubtype;
                }
            }
        }

        // 7. Let subtype be the result of collecting a sequence of code points that are not U+003B (;) from input, given position.
        transition! {
            collect_subtype() {
                require(pre.state == MimeParseState::AwaitingSubtype);

                let (subtype, position) = collect_code_points(
                    pre.input,
                    pre.position,
                    |c: char| c != '\u{003B}',
                );

                update subtype = subtype;
                update position = position;
                update state = MimeParseState::SubtypeCollected;
            }
        }

        transition! {
            validate_subtype() {
                require(pre.state == MimeParseState::SubtypeCollected);

                // No trimming; an empty subtype is accepted only at EOF ("type/").
                let subtype = pre.subtype;
                let valid_subtype = (subtype.len() > 0 || pre.position == pre.input.len())
                    && (forall|i: int| #![auto] 0 <= i < subtype.len()
                        ==> is_http_token_code_point(subtype[i]));

                // 9. Reject invalid subtype bytes.
                if !valid_subtype {
                    update state = MimeParseState::Failure;
                } else {
                    update state = MimeParseState::SubtypeValidated;
                }
            }
        }

        // 10. Let mimeType be a new MIME type record whose type is type, in ASCII lowercase, and subtype is subtype, in ASCII lowercase. 
        transition! {
            create_mime_record() {
                require(pre.state == MimeParseState::SubtypeValidated);

                update type_ = ascii_lowercase(pre.type_);
                update subtype = ascii_lowercase(pre.subtype);
                update state = MimeParseState::AwaitingParameters;
            }
        }

        // The pinned library's params_from_str loop (not WHATWG's map insertion).
        transition! {
            enter_loop() {
                require(pre.state == MimeParseState::AwaitingParameters);

                // 11. While position is not past the end of input: 
                if pre.position < pre.input.len() {
                    update state = MimeParseState::LoopHead;
                } else {
                    update state = MimeParseState::Done;
                }
            }
        }

        transition! {
            read_next_parameter() {
                require(pre.state == MimeParseState::LoopHead);
                match read_parameter(pre.input, pre.position) {
                    ParameterRead::End => {
                        update position = pre.input.len() as int;
                        update state = MimeParseState::Done;
                    },
                    ParameterRead::Invalid => { update state = MimeParseState::Failure; },
                    ParameterRead::Entry(p) => {
                        update parameters = append_parameter(pre.parameters, pre.on_promotion, p);
                        update on_promotion = if pre.parameters.len() == 0 { p.on_promotion } else { None };
                        update position = p.next;
                        update state = if p.next == pre.input.len() { MimeParseState::Done }
                            else { MimeParseState::LoopHead };
                    },
                }
            }
        }

        #[invariant]
        pub fn before_type_collection(&self) -> bool {
            self.state == MimeParseState::Init ==> (
                self.type_ == Seq::<char>::empty()
                && self.subtype == Seq::<char>::empty()
                && self.parameters == Seq::<(Seq<char>, Seq<char>)>::empty()
                && self.position == 0
            )
        }

        #[invariant]
        pub fn before_subtype_collection(&self) -> bool {
            (
                self.state == MimeParseState::TypeCollected
                || self.state == MimeParseState::AwaitingSubtype
            ) ==> (
                self.subtype == Seq::<char>::empty()
                && self.parameters == Seq::<(Seq<char>, Seq<char>)>::empty()
            )
        }

        #[invariant]
        pub fn parameters_empty_after_subtype_collection(&self) -> bool {
            (
                self.state == MimeParseState::SubtypeCollected
                || self.state == MimeParseState::SubtypeValidated
                || self.state == MimeParseState::AwaitingParameters
            ) ==> self.parameters == Seq::<(Seq<char>, Seq<char>)>::empty()
        }

        #[invariant]
        pub fn validated_subtype_is_token_or_eof(&self) -> bool {
            self.state == MimeParseState::SubtypeValidated ==> (
                (self.subtype.len() > 0 || self.position == self.input.len())
                && (forall|i: int| #![auto] 0 <= i < self.subtype.len()
                    ==> is_http_token_code_point(self.subtype[i]))
            )
        }

        #[invariant]
        pub fn position_in_bounds(&self) -> bool {
            0 <= self.position <= self.input.len()
        }

        #[invariant]
        pub fn parameter_cursor(&self) -> bool {
            let at_separator = 0 <= self.position < self.input.len() && self.input[self.position] == ';';
            match self.state {
                MimeParseState::SubtypeCollected | MimeParseState::SubtypeValidated | MimeParseState::AwaitingParameters =>
                    self.position == self.input.len() || at_separator,
                MimeParseState::LoopHead => at_separator,
                _ => true,
            }
        }

        #[invariant]
        pub fn done_is_at_end(&self) -> bool {
            self.state == MimeParseState::Done ==> self.position == self.input.len()
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self, input: Seq<char>) {}

        #[inductive(collect_type)]
        fn collect_type_inductive(pre: Self, post: Self) {
            collect_code_points_position_bounds(pre.input, 0, |c: char| c != '\u{002F}');
        }

        #[inductive(validate_type_and_skip_slash)]
        fn validate_type_and_skip_slash_inductive(pre: Self, post: Self) {}

        #[inductive(collect_subtype)]
        fn collect_subtype_inductive(pre: Self, post: Self) {
            collect_code_points_position_bounds(
                pre.input, pre.position, |c: char| c != '\u{003B}',
            );
            collect_code_points_stopping_condition(pre.input, pre.position, |c: char| c != ';');
        }

        #[inductive(validate_subtype)]
        fn validate_subtype_inductive(pre: Self, post: Self) {}

        #[inductive(create_mime_record)]
        fn create_mime_record_inductive(pre: Self, post: Self) {}

        #[inductive(enter_loop)]
        fn enter_loop_inductive(pre: Self, post: Self) {}

        #[inductive(read_next_parameter)]
        fn read_next_parameter_inductive(pre: Self, post: Self) {
            read_parameter_progress(pre.input, pre.position);
        }
    }
}

// Execution of the parent parser using the generated state-machine relations.

// Initialization determines a unique state and establishes the invariant.
// The supplied initial state is also a witness that the choice in final_state exists.
pub proof fn mime_parse_initialize_properties(
    input: Seq<char>,
    initial: mime_parse_automaton::State,
)
    requires mime_parse_automaton::State::initialize(initial, input),
    ensures
        initial.invariant(),
        forall|state: mime_parse_automaton::State|
            #[trigger] mime_parse_automaton::State::initialize(state, input) ==> state == initial,
        mime_parse_final_state(input) == mime_parse_run(initial),
{
    hide(mime_parse_run);
    reveal(mime_parse_final_state);
}

pub open spec fn mime_parse_terminal(state: MimeParseState) -> bool {
    state == MimeParseState::Done || state == MimeParseState::Failure
}

// Select a successor using the DSL's transition relation. Existence, uniqueness,
// invariant preservation, and progress are proved below for valid nonterminal states.
pub open spec fn mime_parse_step(pre: mime_parse_automaton::State) -> mime_parse_automaton::State {
    if mime_parse_terminal(pre.state) {
        pre
    } else {
        choose|post: mime_parse_automaton::State| mime_parse_automaton::State::next(pre, post)
    }
}

// Every successful parameter iteration advances the cursor. At a fixed cursor
// position, head phases descend toward LoopHead or a terminal state.
pub open spec fn mime_parse_phase_rank(state: MimeParseState) -> nat {
    match state {
        MimeParseState::Init => 7,
        MimeParseState::TypeCollected => 6,
        MimeParseState::AwaitingSubtype => 5,
        MimeParseState::SubtypeCollected => 4,
        MimeParseState::SubtypeValidated => 3,
        MimeParseState::AwaitingParameters => 2,
        MimeParseState::LoopHead => 1,
        _ => 0,
    }
}

// Select an enabled generated proof helper. All field updates remain in the DSL.
pub proof fn mime_parse_next_exists(pre: mime_parse_automaton::State) -> (post: mime_parse_automaton::State)
    requires pre.invariant(), !mime_parse_terminal(pre.state),
    ensures
        mime_parse_automaton::State::next(pre, post),
        post.invariant(),
{
    match pre.state {
        MimeParseState::Init => {
            let post = mime_parse_automaton::take_step::collect_type(pre);
            mime_parse_automaton::show::collect_type(pre, post);
            post
        },
        MimeParseState::TypeCollected => {
            let post = mime_parse_automaton::take_step::validate_type_and_skip_slash(pre);
            mime_parse_automaton::show::validate_type_and_skip_slash(pre, post);
            post
        },
        MimeParseState::AwaitingSubtype => {
            let post = mime_parse_automaton::take_step::collect_subtype(pre);
            mime_parse_automaton::show::collect_subtype(pre, post);
            post
        },
        MimeParseState::SubtypeCollected => {
            let post = mime_parse_automaton::take_step::validate_subtype(pre);
            mime_parse_automaton::show::validate_subtype(pre, post);
            post
        },
        MimeParseState::SubtypeValidated => {
            let post = mime_parse_automaton::take_step::create_mime_record(pre);
            mime_parse_automaton::show::create_mime_record(pre, post);
            post
        },
        MimeParseState::AwaitingParameters => {
            let post = mime_parse_automaton::take_step::enter_loop(pre);
            mime_parse_automaton::show::enter_loop(pre, post);
            post
        },
        MimeParseState::LoopHead => {
            let post = mime_parse_automaton::take_step::read_next_parameter(pre);
            mime_parse_automaton::show::read_next_parameter(pre, post);
            post
        },
        _ => pre,
    }
}

// Prove progress from the generated transition relations, not from copied updates.
pub proof fn mime_parse_next_properties(
    pre: mime_parse_automaton::State,
    post: mime_parse_automaton::State,
)
    requires pre.invariant(), mime_parse_automaton::State::next(pre, post),
    ensures
        post.invariant(),
        !mime_parse_terminal(pre.state),
        post.state != MimeParseState::Init,
        post.input == pre.input,
        pre.position <= post.position,
        pre.position == post.position ==>
            mime_parse_phase_rank(post.state) < mime_parse_phase_rank(pre.state),
{
    case_on_next! { pre, post, mime_parse_automaton => {
        collect_type() => {
            collect_code_points_position_bounds(pre.input, 0, |c: char| c != '\u{002F}');
        }
        validate_type_and_skip_slash() => {}
        collect_subtype() => {
            collect_code_points_position_bounds(pre.input, pre.position, |c: char| c != '\u{003B}');
            collect_code_points_stopping_condition(pre.input, pre.position, |c: char| c != ';');
        }
        validate_subtype() => {}
        create_mime_record() => {}
        enter_loop() => {}
        read_next_parameter() => { read_parameter_progress(pre.input, pre.position); }
    }}
}

pub proof fn mime_parse_next_is_deterministic(
    pre: mime_parse_automaton::State,
    left: mime_parse_automaton::State,
    right: mime_parse_automaton::State,
)
    requires
        mime_parse_automaton::State::next(pre, left),
        mime_parse_automaton::State::next(pre, right),
    ensures left == right,
{
    reveal(mime_parse_automaton::State::next);
    reveal(mime_parse_automaton::State::next_by);
}

pub broadcast proof fn mime_parse_step_correct(pre: mime_parse_automaton::State)
    requires pre.invariant(), !mime_parse_terminal(pre.state),
    ensures
        mime_parse_automaton::State::next(pre, #[trigger] mime_parse_step(pre)),
        mime_parse_step(pre).invariant(),
        mime_parse_step(pre).state != MimeParseState::Init,
        mime_parse_step(pre).input == pre.input,
        pre.position <= mime_parse_step(pre).position,
        pre.position == mime_parse_step(pre).position ==>
            mime_parse_phase_rank(mime_parse_step(pre).state) < mime_parse_phase_rank(pre.state),
{
    mime_parse_next_exists(pre);
    let post = mime_parse_step(pre);
    mime_parse_next_properties(pre, post);
}

// Input is fixed, and either the cursor advances or the phase rank decreases.
pub open spec fn mime_parse_run(pre: mime_parse_automaton::State) -> mime_parse_automaton::State
    decreases
        pre.input.len() - pre.position,
        mime_parse_phase_rank(pre.state),
{
    decreases_by(mime_parse_run_decreases);
    // Totalize on malformed internal states. The initial state satisfies the
    // invariant and step_correct preserves it, so valid runs never take this fallback.
    if !pre.invariant() || mime_parse_terminal(pre.state) {
        pre
    } else {
        mime_parse_run(mime_parse_step(pre))
    }
}

#[verifier::decreases_by]
proof fn mime_parse_run_decreases(pre: mime_parse_automaton::State) {
    if pre.invariant() && !mime_parse_terminal(pre.state) {
        mime_parse_step_correct(pre);
    }
}

// Expose one step to clients without unfolding the recursive runner many times.
// On a terminal state, step is the identity and the final result stays the same.
pub proof fn mime_parse_run_one_step(pre: mime_parse_automaton::State) -> (post: mime_parse_automaton::State)
    requires pre.invariant(),
    ensures
        post == mime_parse_step(pre),
        post.invariant(),
        !mime_parse_terminal(pre.state) ==> mime_parse_automaton::State::next(pre, post),
        mime_parse_run(pre) == mime_parse_run(post),
        mime_parse_terminal(post.state) ==> mime_parse_run(pre) == post,
{
    if !mime_parse_terminal(pre.state) {
        mime_parse_step_correct(pre);
    }
    mime_parse_step(pre)
}

pub open spec fn mime_parse_steps(trace: Seq<mime_parse_automaton::State>) -> bool {
    forall|i: int| 0 <= i && i + 1 < trace.len() ==>
        #[trigger] mime_parse_automaton::State::next(trace[i], trace[i + 1])
}

pub proof fn mime_parse_step_at(trace: Seq<mime_parse_automaton::State>, i: int)
    requires mime_parse_steps(trace), 0 <= i, i + 1 < trace.len(),
    ensures mime_parse_automaton::State::next(trace[i], trace[i + 1]),
{
    reveal(mime_parse_steps);
}

pub open spec fn mime_parse_complete_trace(
    input: Seq<char>, trace: Seq<mime_parse_automaton::State>,
) -> bool {
    &&& trace.len() > 0
    &&& mime_parse_automaton::State::initialize(trace.first(), input)
    &&& mime_parse_steps(trace)
    &&& mime_parse_terminal(trace.last().state)
}

// Construct a real execution witness for the runner, including failure paths.
pub proof fn mime_parse_run_trace(pre: mime_parse_automaton::State) -> (trace: Seq<mime_parse_automaton::State>)
    requires pre.invariant(),
    ensures
        trace.len() > 0,
        trace.first() == pre,
        mime_parse_steps(trace),
        trace.last() == mime_parse_run(pre),
        trace.last().invariant(),
        mime_parse_terminal(trace.last().state),
    decreases
        pre.input.len() - pre.position,
        mime_parse_phase_rank(pre.state),
{
    if mime_parse_terminal(pre.state) {
        seq![pre]
    } else {
        mime_parse_step_correct(pre);
        let post = mime_parse_step(pre);
        let rest = mime_parse_run_trace(post);
        let trace = seq![pre] + rest;
        assert forall|i: int| 0 <= i && i + 1 < trace.len() implies
            #[trigger] mime_parse_automaton::State::next(trace[i], trace[i + 1]) by {
            if i > 0 {
                mime_parse_step_at(rest, i - 1);
            }
        }
        trace
    }
}

pub proof fn mime_parse_final_state_properties(input: Seq<char>)
    ensures
        mime_parse_final_state(input).invariant(),
        mime_parse_terminal(mime_parse_final_state(input).state),
        exists|trace: Seq<mime_parse_automaton::State>|
            #[trigger] mime_parse_complete_trace(input, trace)
                && trace.last() == mime_parse_final_state(input),
{
    let initial = mime_parse_automaton::take_step::initialize(input);
    mime_parse_initialize_properties(input, initial);
    let trace = mime_parse_run_trace(initial);
    // Expose the constructed trace as the existential postcondition's witness.
    assert(mime_parse_complete_trace(input, trace));
}

// Prove collection of any range whose characters meet the condition, stopping
// at the first nonmatching character or EOF. No literal-dependent fuel is needed.
pub proof fn collect_code_points_range(
    input: Seq<char>,
    start: int,
    end: int,
    condition: spec_fn(char) -> bool,
)
    requires
        0 <= start <= end <= input.len(),
        forall|i: int| start <= i < end ==> #[trigger] condition(input[i]),
        end < input.len() ==> !condition(input[end]),
    ensures
        collect_code_points(input, start, condition) == (input.subrange(start, end), end),
    decreases end - start,
{
    if start < end {
        collect_code_points_range(input, start + 1, end, condition);
    }
}

// The parsing contract introduces final_state(input), triggering this theorem
// for any input satisfying the syntax predicate, regardless of its length.
pub broadcast proof fn lemma_mime_parse_plain(input: Seq<char>)
    requires mime_parse_plain_input(input),
    ensures
        #![trigger mime_parse_final_state(input)]
        mime_parse_final_state(input).state == MimeParseState::Done,
        mime_parse_final_state(input).type_ == ascii_lowercase(input.subrange(0, input.index_of('/'))),
        mime_parse_final_state(input).subtype
            == ascii_lowercase(input.subrange(input.index_of('/') + 1, input.len() as int)),
        mime_parse_final_state(input).parameters == Seq::<(Seq<char>, Seq<char>)>::empty(),
        mime_parse_done_view(mime_parse_final_state(input)) == mime_parse_plain_view(input),
{
    hide(mime_parse_run);
    hide(collect_code_points);
    reveal(mime_parse_automaton::State::next);
    reveal(mime_parse_automaton::State::next_by);
    let slash = input.index_of('/');
    collect_code_points_range(input, 0, slash, |c: char| c != '/');
    collect_code_points_range(input, slash + 1, input.len() as int, |c: char| c != ';');
    let initial = mime_parse_automaton::take_step::initialize(input);
    mime_parse_initialize_properties(input, initial);
    let s = mime_parse_run_one_step(initial);
    let s = mime_parse_run_one_step(s);
    let s = mime_parse_run_one_step(s);
    let s = mime_parse_run_one_step(s);
    let s = mime_parse_run_one_step(s);
    mime_parse_run_one_step(s);
}

// Expose the existing last-plus theorem when a parsed subtype is projected.
pub broadcast proof fn lemma_mime_parse_suffix_index(subtype: Seq<char>)
    ensures
        #![trigger mime_parse_subtype_and_suffix(subtype)]
        match subtype.index_of_last('+') {
            Some(index) => {
                &&& 0 <= index < subtype.len()
                &&& subtype[index] == '+'
                &&& forall|j: int| index < j < subtype.len() ==> subtype[j] != '+'
            },
            None => !subtype.contains('+'),
        },
{
    subtype.index_of_last_ensures('+');
}

// Reveal sequence-index witnesses from literal character facts. PR #3196 allows
// StrGetChar triggers; scope the bridge to parsing syntax/view queries.
pub broadcast proof fn lemma_mime_parse_strlit_index(s: &str, i: int)
    ensures
        #![trigger mime_parse_plain_input(s@), strslice_get_char(s, i)]
        #![trigger mime_parse_plain_view(s@), strslice_get_char(s, i)]
        strslice_get_char(s, i) == s@[i],
{}

// Relate normalized components to literal views by their length and contents.
pub broadcast proof fn lemma_mime_parse_lowercase_str(input: Seq<char>, expected: &str)
    requires
        input.len() == expected@.len(),
        forall|i: int| 0 <= i < input.len()
            ==> ascii_lowercase(input)[i] == #[trigger] expected@[i],
    ensures
        #![trigger ascii_lowercase(input), expected@]
        ascii_lowercase(input) == expected@,
{
}

// Keep essence equality instantiation tied to a parsed plain-MIME view rather
// than every MIME essence comparison in the classifier.
pub broadcast proof fn lemma_mime_parse_plain_essence_str(input: Seq<char>, expected: &str)
    requires
        mime_parse_plain_input(input),
        essence_str_view(&mime_parse_plain_view(input)).len() == expected@.len(),
        forall|i: int| 0 <= i < expected@.len() ==>
            essence_str_view(&mime_parse_plain_view(input))[i] == #[trigger] expected@[i],
    ensures
        #![trigger mime_parse_plain_view(input), expected@]
        essence_str_view(&mime_parse_plain_view(input)) == expected@,
{
}

// Normalization cannot introduce a suffix separator into a plus-free input.
pub broadcast proof fn lemma_mime_parse_plain_no_plus(input: Seq<char>)
    requires mime_parse_plain_input(input), !input.contains('+'),
    ensures
        #![trigger mime_parse_plain_view(input)]
        mime_parse_plain_view(input).suffix == None,
        mime_parse_plain_view(input).subtype
            == ascii_lowercase(input.subrange(input.index_of('/') + 1, input.len() as int)),
{
    let slash = input.index_of('/');
    let subtype = ascii_lowercase(input.subrange(slash + 1, input.len() as int));
    subtype.index_of_last_ensures('+');
}

// A plus in the input's subtype remains at the corresponding position after
// normalization. Trigger on the literal character so clients need no position hint.
pub broadcast proof fn lemma_mime_parse_plain_plus(s: &str, i: int)
    requires
        mime_parse_plain_input(s@),
        s@.index_of('/') < i < s@.len(),
        strslice_get_char(s, i) == '+',
    ensures
        #![trigger mime_parse_plain_view(s@), strslice_get_char(s, i)]
        ascii_lowercase(s@.subrange(s@.index_of('/') + 1, s@.len() as int))[
            i - s@.index_of('/') - 1
        ] == '+',
        ascii_lowercase(s@.subrange(s@.index_of('/') + 1, s@.len() as int))
            .contains('+'),
        s@.index_of('/') + 1 < i ==> mime_parse_plain_view(s@).suffix.is_some(),
{
    let input = s@;
    let slash = input.index_of('/');
    let subtype = ascii_lowercase(input.subrange(slash + 1, input.len() as int));
    subtype.index_of_last_ensures('+');
}

pub broadcast group mime_parse_lemmas {
    lemma_mime_parse_plain,
    lemma_mime_parse_suffix_index,
    lemma_mime_parse_strlit_index,
    lemma_mime_parse_lowercase_str,
    lemma_mime_parse_plain_essence_str,
    lemma_mime_parse_plain_no_plus,
    lemma_mime_parse_plain_plus,
}

// Collection advances the cursor without passing the end of input.
pub proof fn collect_code_points_position_bounds(
    input: Seq<char>,
    position: int,
    condition: spec_fn(char) -> bool,
)
    requires 0 <= position <= input.len(),
    ensures position <= collect_code_points(input, position, condition).1 <= input.len(),
    decreases input.len() - position,
{
    if position < input.len() && condition(input[position]) {
        collect_code_points_position_bounds(input, position + 1, condition);
    }
}

// Collection stops at the end of input or at a character that does not meet the condition.
pub proof fn collect_code_points_stopping_condition(
    input: Seq<char>,
    position: int,
    condition: spec_fn(char) -> bool,
)
    requires 0 <= position <= input.len(),
    ensures ({
        let end = collect_code_points(input, position, condition).1;
        end == input.len() || (0 <= end < input.len() && !condition(input[end]))
    }),
    decreases input.len() - position,
{
    if position < input.len() && condition(input[position]) {
        collect_code_points_stopping_condition(input, position + 1, condition);
    }
}

// Optional projection of the completed, ordered list (`None` for no entries).
pub open spec fn parameter_result(
    final_state: mime_parse_automaton::State,
) -> Option<Seq<(Seq<char>, Seq<char>)>>
    recommends final_state.state == MimeParseState::Done,
{
    if final_state.parameters.len() == 0 {
        None
    } else {
        Some(final_state.parameters)
    }
}

pub proof fn input_preserved(
    pre: mime_parse_automaton::State,
    post: mime_parse_automaton::State,
)
    requires
        mime_parse_automaton::State::next(pre, post),
    ensures post.input == pre.input, post.state != MimeParseState::Init,
{
    reveal(mime_parse_automaton::State::next);
    reveal(mime_parse_automaton::State::next_by);
}

pub proof fn done_is_terminal(
    pre: mime_parse_automaton::State,
    post: mime_parse_automaton::State,
)
    requires pre.state == MimeParseState::Done,
    ensures !mime_parse_automaton::State::next(pre, post),
{
    reveal(mime_parse_automaton::State::next);
    reveal(mime_parse_automaton::State::next_by);
}

// Failure has no outgoing transitions.
pub proof fn failure_is_terminal(
    pre: mime_parse_automaton::State,
    post: mime_parse_automaton::State,
)
    requires pre.state == MimeParseState::Failure,
    ensures !mime_parse_automaton::State::next(pre, post),
{
    reveal(mime_parse_automaton::State::next);
    reveal(mime_parse_automaton::State::next_by);
}

} // verus!
