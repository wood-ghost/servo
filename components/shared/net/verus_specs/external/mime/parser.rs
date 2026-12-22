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
use vstd::utf8::{encode_scalar, encode_utf8};

use super::http_quoted_string::{
    QuotedStringError, collect_http_quoted_string, collect_http_quoted_string_properties,
};
use super::mime::{MimeView, essence_str_view};
use super::utils::{
    ascii_lowercase, collect_code_points, is_http_token_code_point, is_http_whitespace,
    is_rust_quoted_value_char, remove_trailing_http_whitespace,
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
// TODO: Reconcile the remaining WHATWG-shaped transitions (e.g. duplicate-name
// filtering) with mime 0.3.17 before establishing general library correspondence.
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

// mime 0.3.17 wraps these internal errors in its public FromStrError.
// https://docs.rs/mime/0.3.17/src/mime/parse.rs.html#10-19
pub ghost enum MimeParseError {
    MissingSlash,
    MissingEqual,
    MissingQuote,
    InvalidToken { pos: nat, byte: u8 },
}

// The automata index chars, but mime reports the offset and value of the first
// rejected byte in the original UTF-8 input.
pub open spec fn mime_invalid_token(input: Seq<char>, position: int) -> MimeParseError
    recommends 0 <= position < input.len(),
{
    MimeParseError::InvalidToken {
        pos: encode_utf8(input.subrange(0, position)).len(),
        byte: encode_scalar(input[position] as u32)[0],
    }
}

// Type and subtype validation happens after collection. Locate the first bad
// character for the diagnostic without changing where collection stops.
pub open spec fn mime_component_error(input: Seq<char>, start: int) -> MimeParseError
    recommends 0 <= start <= input.len(),
{
    let (_, pos) = collect_code_points(input, start, |c: char| is_http_token_code_point(c));
    if pos < input.len() {
        mime_invalid_token(input, pos)
    } else {
        // Only type validation can fail at EOF without an invalid byte.
        MimeParseError::MissingSlash
    }
}

pub ghost enum MimeParseState {
    Init,
    LeadingWhitespaceChecked,
    TypeCollected,
    AwaitingSubtype,
    SubtypeCollected,
    SubtypeTrailingWhitespaceChecked,
    SubtypeValidated,
    AwaitingParameters,
    LoopHead,
    SemicolonSkipped,
    ParameterSpacesSkipped,
    ParameterNameCollected,
    ParameterNameLowercased,
    AwaitingParameterValue,
    ReadyToParseParameterValue,
    QuotedParameterValueCollected,
    UnquotedParameterValueCollected,
    UnquotedParameterValueTrimmed,
    Done,
    Failure(MimeParseError),
}

// https://mimesniff.spec.whatwg.org/#parsing-a-mime-type
state_machine! {
    mime_parse_automaton {
        fields {
            pub input: Seq<char>,
            pub type_: Seq<char>,
            pub subtype: Seq<char>,
            // Ordered accumulator; parameter insertion will enforce unique names.
            pub parameters: Seq<(Seq<char>, Seq<char>)>,
            pub parameter_name: Seq<char>,
            // The phase distinguishes an uncollected value from a collected empty string.
            pub parameter_value: Seq<char>,
            pub position: int,
            pub state: MimeParseState,
        }

        init! {
            initialize(input: Seq<char>) {
                init input = input;
                init type_ = Seq::empty();
                init subtype = Seq::empty();
                init parameters = Seq::empty();
                init parameter_name = Seq::empty();
                init parameter_value = Seq::empty();
                init position = 0;
                init state = MimeParseState::Init;
            }
        }

        // 1. WHATWG: Remove any leading and trailing HTTP whitespace from input.
        // 1. mime: Parse the input without trimming it. Reject leading HTTP whitespace.
        transition! {
            check_leading_whitespace() {
                require(pre.state == MimeParseState::Init);

                if pre.input.len() > 0 && is_http_whitespace(pre.input[0]) {
                    update state = MimeParseState::Failure(mime_invalid_token(pre.input, 0));
                } else {
                    update state = MimeParseState::LeadingWhitespaceChecked;
                }
            }
        }

        // 2. Let position be a position variable for input, initially pointing at the start of input.
        // 3. Let type be the result of collecting a sequence of code points that are not U+002F (/) from input, given position.
        transition! {
            collect_type() {
                require(pre.state == MimeParseState::LeadingWhitespaceChecked);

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
                    update state = MimeParseState::Failure(mime_component_error(pre.input, 0));
                // 5. If position is past the end of input, then return failure. 
                } else if pre.position >= pre.input.len() {
                    update state = MimeParseState::Failure(MimeParseError::MissingSlash);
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

        // 8. WHATWG: Remove any trailing HTTP whitespace from subtype.
        // 8. mime: Reject trailing HTTP whitespace with InvalidToken.
        transition! {
            check_subtype_trailing_whitespace() {
                require(pre.state == MimeParseState::SubtypeCollected);

                if pre.subtype.len() > 0 && is_http_whitespace(pre.subtype.last()) {
                    // Report the first invalid byte, even if it precedes the trailing whitespace.
                    update state = MimeParseState::Failure(mime_component_error(
                        pre.input, pre.type_.len() as int + 1,
                    ));
                } else {
                    update state = MimeParseState::SubtypeTrailingWhitespaceChecked;
                }
            }
        }

        // 9. If subtype is the empty string or does not solely contain HTTP token code points, then return failure.
        // 9. mime: Allow an empty subtype only at EOF.
        transition! {
            validate_subtype() {
                require(pre.state == MimeParseState::SubtypeTrailingWhitespaceChecked);

                let valid_subtype = (pre.subtype.len() == 0 ==> pre.position == pre.input.len())
                    && (forall|i: int| #![auto] 0 <= i < pre.subtype.len()
                        ==> is_http_token_code_point(pre.subtype[i]));

                if !valid_subtype {
                    update state = MimeParseState::Failure(mime_component_error(
                        pre.input, pre.type_.len() as int + 1,
                    ));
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

        // The parameter loop of https://mimesniff.spec.whatwg.org/#parsing-a-mime-type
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
            check_loop_continuation() {
                require(pre.state == MimeParseState::LoopHead);

                // 11. While position is not past the end of input: 
                if pre.position < pre.input.len() {
                    update state = MimeParseState::SemicolonSkipped;
                    // 11.1 Advance position by 1. (This skips past U+003B (;).) 
                    update position = pre.position + 1;
                } else {
                    update state = MimeParseState::Done;
                }
            }
        }

        // 11.2 Collect a sequence of code points that are HTTP whitespace from input given position. 
        // 11.2 mime: Skip only SPACE characters. Reject TAB, LF, and CR with InvalidToken.
        transition! {
            skip_parameter_spaces() {
                require(pre.state == MimeParseState::SemicolonSkipped);

                let (_, position) = collect_code_points(
                    pre.input,
                    pre.position,
                    |c: char| c == '\u{0020}',
                );

                if position < pre.input.len() && is_http_whitespace(pre.input[position]) {
                    update state = MimeParseState::Failure(mime_invalid_token(pre.input, position));
                } else {
                    update position = position;
                    update state = MimeParseState::ParameterSpacesSkipped;
                }
            }
        }

        // 11.3 Let parameterName be the result of collecting a sequence of code points that are not U+003B (;) or U+003D (=) from input, given position. 
        transition! {
            collect_parameter_name() {
                require(pre.state == MimeParseState::ParameterSpacesSkipped);

                let (parameter_name, position) = collect_code_points(
                    pre.input,
                    pre.position,
                    |c: char| c != '\u{003B}' && c != '\u{003D}',
                );

                // mime: Reject an empty parameter name with InvalidToken unless the cursor is at EOF.
                if parameter_name.len() == 0 && position < pre.input.len() {
                    update state = MimeParseState::Failure(mime_invalid_token(pre.input, position));
                // mime: Reject a parameter name containing non-token characters with
                // InvalidToken at the first invalid byte, before parsing the value.
                } else if !parameter_name.all(|c: char| is_http_token_code_point(c)) {
                    update state = MimeParseState::Failure(mime_component_error(pre.input, pre.position));
                } else {
                    update parameter_name = parameter_name;
                    update position = position;
                    update state = MimeParseState::ParameterNameCollected;
                }
            }
        }

        // 11.4 Set parameterName to parameterName, in ASCII lowercase. 
        transition! {
            lowercase_parameter_name() {
                require(pre.state == MimeParseState::ParameterNameCollected);

                update parameter_name = ascii_lowercase(pre.parameter_name);
                update state = MimeParseState::ParameterNameLowercased;
            }
        }

        transition! {
            handle_parameter_name_delimiter() {
                require(pre.state == MimeParseState::ParameterNameLowercased);

                // 11.5 If position is not past the end of input, then:
                if pre.position < pre.input.len() {
                    // 11.5.1 If the code point at position within input is U+003B (;), then continue.
                    if pre.input[pre.position] == '\u{003B}' {
                        // mime: A parameter name must be followed by '='. Reject ';' with InvalidToken.
                        update state = MimeParseState::Failure(mime_invalid_token(pre.input, pre.position));
                    } else {
                        // 11.5.2 Advance position by 1. (This skips past U+003D (=).) 
                        update position = pre.position + 1;
                        update state = MimeParseState::AwaitingParameterValue;
                    } 
                } else {
                    // 11.6 If position is past the end of input, then break. 
                    // WHATWG ignores the incomplete parameter and returns those already stored.
                    // mime: At EOF, report MissingEqual only if a name was collected; a trailing semicolon followed by zero or more spaces is valid.
                    if pre.parameter_name.len() > 0 {
                        update state = MimeParseState::Failure(MimeParseError::MissingEqual);
                    } else {
                        update state = MimeParseState::Done;
                    }
                }
            }
        }

        transition! {
            check_parameter_value_available() {
                require(pre.state == MimeParseState::AwaitingParameterValue);

                // 11.6 If position is past the end of input, then break. 
                if pre.position >= pre.input.len() {
                    // mime: Store the parameter with an empty value if EOF immediately follows '='.
                    update parameter_value = Seq::empty();
                    update parameters = pre.parameters.push(
                        (pre.parameter_name, Seq::empty()),
                    );
                    update state = MimeParseState::Done;
                } else {
                    // 11.7. Let parameterValue be null; the phase uses an empty placeholder.
                    update parameter_value = Seq::empty();
                    update state = MimeParseState::ReadyToParseParameterValue;
                }
            }
        }

        transition! {
            collect_parameter_value() {
                require(pre.state == MimeParseState::ReadyToParseParameterValue);
                require(0 <= pre.position < pre.input.len());

                // 11.8 If the code point at position within input is U+0022 ("), then: 
                if pre.input[pre.position] == '\u{0022}' {
                    // Rust mime 0.3.17 comparison (source inspection): text/html;foo=""
                    // is rejected with MissingQuote for this exact input. WHATWG accepts
                    // the empty quoted value and ultimately stores foo -> "".
                    // 11.8.1 Set parameterValue to the result of collecting an HTTP quoted string from input, given position and true. 
                    match collect_http_quoted_string(pre.input, pre.position, true) {
                        Ok((parameter_value, after_quote)) => {
                            // 11.8.2 Collect a sequence of code points that are not U+003B (;) from input, given position
                            // Rust deviation: only SPACE is accepted after a quoted value,
                            // before a semicolon or EOF. Other trailing text is InvalidToken.
                            let (_, position) = collect_code_points(
                                pre.input, after_quote, |c: char| c == '\u{0020}',
                            );
                            if position < pre.input.len() && pre.input[position] != '\u{003B}' {
                                update state = MimeParseState::Failure(mime_invalid_token(pre.input, position));
                            } else {
                                update parameter_value = parameter_value;
                                update position = position;
                                update state = MimeParseState::QuotedParameterValueCollected;
                            }
                        },
                        Err(QuotedStringError::MissingQuote) => {
                            update state = MimeParseState::Failure(MimeParseError::MissingQuote);
                        },
                        Err(QuotedStringError::InvalidToken(invalid_at)) => {
                            update state = MimeParseState::Failure(mime_invalid_token(pre.input, invalid_at));
                        },
                    }
                } else {
                    // 11.9. Otherwise: 
                    // 11.9.1. Set parameterValue to the result of collecting a sequence of code points that are not U+003B (;) from input, given position.  
                    let (unquoted_value, unquoted_position) = collect_code_points(
                        pre.input,
                        pre.position,
                        |c: char| c != '\u{003B}',
                    );
                    // mime: Reject an unquoted parameter value containing non-token
                    // characters with InvalidToken at the first invalid byte.
                    if !unquoted_value.all(|c: char| is_http_token_code_point(c)) {
                        update state = MimeParseState::Failure(mime_component_error(pre.input, pre.position));
                    } else {
                        update parameter_value = unquoted_value;
                        update position = unquoted_position;
                        update state = MimeParseState::UnquotedParameterValueCollected;
                    }
                }
            }
        }

        // 11.9.2. Remove any trailing HTTP whitespace from parameterValue.
        transition! {
            trim_unquoted_parameter_value() {
                require(pre.state == MimeParseState::UnquotedParameterValueCollected);

                update parameter_value = remove_trailing_http_whitespace(pre.parameter_value);
                update state = MimeParseState::UnquotedParameterValueTrimmed;
            }
        }

        // 11.9.3. If parameterValue is the empty string, then continue.
        transition! {
            reject_empty_unquoted_value() {
                require(pre.state == MimeParseState::UnquotedParameterValueTrimmed);
                require(pre.parameter_value.len() == 0);
                // mime: Reject the ';' immediately after '='. Step 11.6 handles EOF.
                require(0 <= pre.position < pre.input.len() && pre.input[pre.position] == '\u{003B}');
                update state = MimeParseState::Failure(mime_invalid_token(pre.input, pre.position));
            }
        }

        // 11.10. Store the parameter only if all four conditions hold.
        // NOTE: This transition intentionally differs from mime 0.3.17 in two respects:
        // 1. It keeps only the first entry for each parameter name. mime retains
        //    duplicates in insertion order, but get_param() returns the first match.
        //    Step 11.6 bypasses this check: at EOF immediately after '=', it appends
        //    the empty value even for a duplicate name (e.g. `text/html;foo=first;foo=`).
        // 2. It preserves the case of charset values. mime converts them to ASCII
        //    lowercase (e.g. "UTF-8" to "utf-8"). The classifier's charset constants
        //    already use lowercase "utf-8".
        //
        // NOTE: The model intentionally does not reproduce a confirmed bug in mime 0.3.17.
        // For `text/html; charset="utf-8";foo=bar` (exactly one SPACE after the
        // first semicolon), the model stores `utf-8`, whereas mime returns `"utf-`
        // through both `params()` and `get_param("charset")`.
        // When a subsequent parameter is encountered, mime reconstructs the charset
        // value's byte indices assuming an unquoted value, overlooking the opening quote.
        // https://docs.rs/mime/0.3.17/src/mime/parse.rs.html#280-289
        transition! {
            store_parameter_if_valid() {
                require(
                    pre.state == MimeParseState::QuotedParameterValueCollected
                    || (
                        pre.state == MimeParseState::UnquotedParameterValueTrimmed
                        && pre.parameter_value.len() > 0
                    )
                );

                // parameterName is not the empty string 
                // parameterName solely contains HTTP token code points
                let name_is_valid = pre.parameter_name.len() > 0
                    && (forall|i: int| #![auto] 0 <= i < pre.parameter_name.len()
                        ==> is_http_token_code_point(pre.parameter_name[i]));

                // parameterValue solely contains HTTP quoted-string token code points
                // mime: Quoted values may contain Unicode beyond U+00FF, but not ASCII
                // controls or DEL. Unquoted values must be HTTP tokens.
                let value_is_valid = if pre.state == MimeParseState::QuotedParameterValueCollected {
                    pre.parameter_value.all(|c: char| is_rust_quoted_value_char(c))
                } else {
                    pre.parameter_value.all(|c: char| is_http_token_code_point(c))
                };

                // mimeType’s parameters[parameterName] does not exist
                let name_is_absent = forall|i: int| #![auto]
                    0 <= i < pre.parameters.len()
                        ==> pre.parameters[i].0 != pre.parameter_name;

                if name_is_valid && value_is_valid && name_is_absent {
                    // then set mimeType’s parameters[parameterName] to parameterValue. 
                    update parameters = pre.parameters.push(
                        (pre.parameter_name, pre.parameter_value),
                    );
                }

                // Invalid parameters and duplicate names are ignored.
                update state = MimeParseState::LoopHead;
            }
        }

        #[invariant]
        pub fn before_type_collection(&self) -> bool {
            (
                self.state == MimeParseState::Init
                || self.state == MimeParseState::LeadingWhitespaceChecked
            ) ==> (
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
                || self.state == MimeParseState::SubtypeTrailingWhitespaceChecked
                || self.state == MimeParseState::SubtypeValidated
                || self.state == MimeParseState::AwaitingParameters
            ) ==> self.parameters == Seq::<(Seq<char>, Seq<char>)>::empty()
        }

        #[invariant]
        pub fn validated_subtype_is_token_or_empty_at_eof(&self) -> bool {
            self.state == MimeParseState::SubtypeValidated ==> (
                (self.subtype.len() == 0 ==> self.position == self.input.len())
                && (forall|i: int| #![auto] 0 <= i < self.subtype.len()
                    ==> is_http_token_code_point(self.subtype[i]))
            )
        }

        // Use an empty placeholder in the existing pre-value phases.
        #[invariant]
        pub fn parameter_value_empty_before_collection(&self) -> bool {
            (
                self.state == MimeParseState::Init
                || self.state == MimeParseState::ReadyToParseParameterValue
            )
                ==> self.parameter_value == Seq::<char>::empty()
        }

        #[invariant]
        pub fn position_in_bounds(&self) -> bool {
            0 <= self.position <= self.input.len()
        }

        // The value-availability transition establishes the collector's entry guard.
        #[invariant]
        pub fn ready_to_parse_value_in_bounds(&self) -> bool {
            self.state == MimeParseState::ReadyToParseParameterValue
                ==> self.position < self.input.len()
        }

        // Step 11.9.1 excludes whitespace, so trimming cannot turn a nonempty
        // value into an empty one. An empty value here stopped at a semicolon.
        #[invariant]
        pub fn unquoted_value_is_token_or_at_semicolon(&self) -> bool {
            (self.state == MimeParseState::UnquotedParameterValueCollected
                || self.state == MimeParseState::UnquotedParameterValueTrimmed) ==> {
                &&& self.parameter_value.all(|c: char| is_http_token_code_point(c))
                &&& self.parameter_value.len() == 0 ==> (
                    0 <= self.position < self.input.len() && self.input[self.position] == '\u{003B}'
                )
            }
        }

        #[invariant]
        pub fn done_is_at_end(&self) -> bool {
            self.state == MimeParseState::Done ==> self.position == self.input.len()
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self, input: Seq<char>) {}

        #[inductive(check_leading_whitespace)]
        fn check_leading_whitespace_inductive(pre: Self, post: Self) {}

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
        }

        #[inductive(check_subtype_trailing_whitespace)]
        fn check_subtype_trailing_whitespace_inductive(pre: Self, post: Self) {}

        #[inductive(validate_subtype)]
        fn validate_subtype_inductive(pre: Self, post: Self) {}

        #[inductive(create_mime_record)]
        fn create_mime_record_inductive(pre: Self, post: Self) {}

        #[inductive(enter_loop)]
        fn enter_loop_inductive(pre: Self, post: Self) {}

        #[inductive(check_loop_continuation)]
        fn check_loop_continuation_inductive(pre: Self, post: Self) {}

        #[inductive(skip_parameter_spaces)]
        fn skip_parameter_spaces_inductive(pre: Self, post: Self) {
            collect_code_points_position_bounds(
                pre.input, pre.position, |c: char| c == '\u{0020}',
            );
        }

        #[inductive(collect_parameter_name)]
        fn collect_parameter_name_inductive(pre: Self, post: Self) {
            collect_code_points_position_bounds(
                pre.input, pre.position, |c: char| c != '\u{003B}' && c != '\u{003D}',
            );
        }

        #[inductive(lowercase_parameter_name)]
        fn lowercase_parameter_name_inductive(pre: Self, post: Self) {}

        #[inductive(handle_parameter_name_delimiter)]
        fn handle_parameter_name_delimiter_inductive(pre: Self, post: Self) {}

        #[inductive(check_parameter_value_available)]
        fn check_parameter_value_available_inductive(pre: Self, post: Self) {}

        #[inductive(collect_parameter_value)]
        fn collect_parameter_value_inductive(pre: Self, post: Self) {
            if pre.input[pre.position] != '\u{0022}' {
                collect_code_points_position_bounds(
                    pre.input, pre.position, |c: char| c != '\u{003B}',
                );
            } else {
                collect_http_quoted_string_properties(pre.input, pre.position, true);
                if let Ok((_, after_quote)) = collect_http_quoted_string(pre.input, pre.position, true) {
                    collect_code_points_position_bounds(
                        pre.input, after_quote, |c: char| c == '\u{0020}',
                    );
                }
            }
            // TODO: Recheck this proof against the real quoted-string automaton, not the stub.
            // The proof above now uses the completed-trace theorem for the Rust model.
        }

        #[inductive(trim_unquoted_parameter_value)]
        fn trim_unquoted_parameter_value_inductive(pre: Self, post: Self) {}

        #[inductive(reject_empty_unquoted_value)]
        fn reject_empty_unquoted_value_inductive(pre: Self, post: Self) {}

        #[inductive(store_parameter_if_valid)]
        fn store_parameter_if_valid_inductive(pre: Self, post: Self) {}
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
    state is Done || state is Failure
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

// At a fixed cursor position, phases descend toward LoopHead or a terminal state.
// LoopHead can restart the parameter phases only by advancing the cursor.
pub open spec fn mime_parse_phase_rank(state: MimeParseState) -> nat {
    match state {
        MimeParseState::Init => 18,
        MimeParseState::LeadingWhitespaceChecked => 17,
        MimeParseState::TypeCollected => 16,
        MimeParseState::AwaitingSubtype => 15,
        MimeParseState::SubtypeCollected => 14,
        MimeParseState::SubtypeTrailingWhitespaceChecked => 13,
        MimeParseState::SubtypeValidated => 12,
        MimeParseState::AwaitingParameters => 11,
        MimeParseState::SemicolonSkipped => 10,
        MimeParseState::ParameterSpacesSkipped => 9,
        MimeParseState::ParameterNameCollected => 8,
        MimeParseState::ParameterNameLowercased => 7,
        MimeParseState::AwaitingParameterValue => 6,
        MimeParseState::ReadyToParseParameterValue => 5,
        MimeParseState::UnquotedParameterValueCollected => 4,
        MimeParseState::UnquotedParameterValueTrimmed | MimeParseState::QuotedParameterValueCollected => 3,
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
            let post = mime_parse_automaton::take_step::check_leading_whitespace(pre);
            mime_parse_automaton::show::check_leading_whitespace(pre, post);
            post
        },
        MimeParseState::LeadingWhitespaceChecked => {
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
            let post = mime_parse_automaton::take_step::check_subtype_trailing_whitespace(pre);
            mime_parse_automaton::show::check_subtype_trailing_whitespace(pre, post);
            post
        },
        MimeParseState::SubtypeTrailingWhitespaceChecked => {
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
            let post = mime_parse_automaton::take_step::check_loop_continuation(pre);
            mime_parse_automaton::show::check_loop_continuation(pre, post);
            post
        },
        MimeParseState::SemicolonSkipped => {
            let post = mime_parse_automaton::take_step::skip_parameter_spaces(pre);
            mime_parse_automaton::show::skip_parameter_spaces(pre, post);
            post
        },
        MimeParseState::ParameterSpacesSkipped => {
            let post = mime_parse_automaton::take_step::collect_parameter_name(pre);
            mime_parse_automaton::show::collect_parameter_name(pre, post);
            post
        },
        MimeParseState::ParameterNameCollected => {
            let post = mime_parse_automaton::take_step::lowercase_parameter_name(pre);
            mime_parse_automaton::show::lowercase_parameter_name(pre, post);
            post
        },
        MimeParseState::ParameterNameLowercased => {
            let post = mime_parse_automaton::take_step::handle_parameter_name_delimiter(pre);
            mime_parse_automaton::show::handle_parameter_name_delimiter(pre, post);
            post
        },
        MimeParseState::AwaitingParameterValue => {
            let post = mime_parse_automaton::take_step::check_parameter_value_available(pre);
            mime_parse_automaton::show::check_parameter_value_available(pre, post);
            post
        },
        MimeParseState::ReadyToParseParameterValue => {
            let post = mime_parse_automaton::take_step::collect_parameter_value(pre);
            mime_parse_automaton::show::collect_parameter_value(pre, post);
            post
        },
        MimeParseState::UnquotedParameterValueCollected => {
            let post = mime_parse_automaton::take_step::trim_unquoted_parameter_value(pre);
            mime_parse_automaton::show::trim_unquoted_parameter_value(pre, post);
            post
        },
        MimeParseState::UnquotedParameterValueTrimmed => {
            if pre.parameter_value.len() == 0 {
                let post = mime_parse_automaton::take_step::reject_empty_unquoted_value(pre);
                mime_parse_automaton::show::reject_empty_unquoted_value(pre, post);
                post
            } else {
                let post = mime_parse_automaton::take_step::store_parameter_if_valid(pre);
                mime_parse_automaton::show::store_parameter_if_valid(pre, post);
                post
            }
        },
        MimeParseState::QuotedParameterValueCollected => {
            let post = mime_parse_automaton::take_step::store_parameter_if_valid(pre);
            mime_parse_automaton::show::store_parameter_if_valid(pre, post);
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
        check_leading_whitespace() => {}
        collect_type() => {
            collect_code_points_position_bounds(pre.input, 0, |c: char| c != '\u{002F}');
        }
        validate_type_and_skip_slash() => {}
        collect_subtype() => {
            collect_code_points_position_bounds(pre.input, pre.position, |c: char| c != '\u{003B}');
        }
        check_subtype_trailing_whitespace() => {}
        validate_subtype() => {}
        create_mime_record() => {}
        enter_loop() => {}
        check_loop_continuation() => {}
        skip_parameter_spaces() => {
            collect_code_points_position_bounds(pre.input, pre.position, |c: char| c == '\u{0020}');
        }
        collect_parameter_name() => {
            collect_code_points_position_bounds(pre.input, pre.position, |c: char| c != '\u{003B}' && c != '\u{003D}');
        }
        lowercase_parameter_name() => {}
        handle_parameter_name_delimiter() => {}
        check_parameter_value_available() => {}
        collect_parameter_value() => {
            if pre.input[pre.position] == '\u{0022}' {
                collect_http_quoted_string_properties(pre.input, pre.position, true);
                if let Ok((_, after_quote)) = collect_http_quoted_string(pre.input, pre.position, true) {
                    collect_code_points_position_bounds(pre.input, after_quote, |c: char| c == '\u{0020}');
                }
            } else {
                collect_code_points_position_bounds(pre.input, pre.position, |c: char| c != '\u{003B}');
            }
        }
        trim_unquoted_parameter_value() => {}
        reject_empty_unquoted_value() => {}
        store_parameter_if_valid() => {}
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
        {
            let post = mime_parse_step(pre);
            &&& post.input == pre.input
            &&& pre.position <= post.position
            &&& pre.position == post.position ==>
                mime_parse_phase_rank(post.state) < mime_parse_phase_rank(pre.state)
        },
{
    mime_parse_next_exists(pre);
    let post = mime_parse_step(pre);
    mime_parse_next_properties(pre, post);
}

// Every step preserves the input and either advances the cursor or decreases the phase rank.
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

// Interpret a completed accumulator as the parent's optional parameter map.
// None represents WHATWG's empty map, including when all parameters were ignored.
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

// Every step preserves input and cannot return to Init.
pub proof fn mime_parse_input_preserved(
    pre: mime_parse_automaton::State,
    post: mime_parse_automaton::State,
)
    requires mime_parse_automaton::State::next(pre, post),
    ensures post.input == pre.input, post.state != MimeParseState::Init,
{
    case_on_next! { pre, post, mime_parse_automaton => {
        check_leading_whitespace() => {}
        collect_type() => {}
        validate_type_and_skip_slash() => {}
        collect_subtype() => {}
        check_subtype_trailing_whitespace() => {}
        validate_subtype() => {}
        create_mime_record() => {}
        enter_loop() => {}
        check_loop_continuation() => {}
        skip_parameter_spaces() => {}
        collect_parameter_name() => {}
        lowercase_parameter_name() => {}
        handle_parameter_name_delimiter() => {}
        check_parameter_value_available() => {}
        collect_parameter_value() => {}
        trim_unquoted_parameter_value() => {}
        reject_empty_unquoted_value() => {}
        store_parameter_if_valid() => {}
    }}
}

pub proof fn done_is_terminal(
    pre: mime_parse_automaton::State,
    post: mime_parse_automaton::State,
)
    requires pre.state == MimeParseState::Done,
    ensures !mime_parse_automaton::State::next(pre, post),
{
    if mime_parse_automaton::State::next(pre, post) {
        case_on_next! { pre, post, mime_parse_automaton => {
            check_leading_whitespace() => {}
            collect_type() => {}
            validate_type_and_skip_slash() => {}
            collect_subtype() => {}
            check_subtype_trailing_whitespace() => {}
            validate_subtype() => {}
            create_mime_record() => {}
            enter_loop() => {}
            check_loop_continuation() => {}
            skip_parameter_spaces() => {}
            collect_parameter_name() => {}
            lowercase_parameter_name() => {}
            handle_parameter_name_delimiter() => {}
            check_parameter_value_available() => {}
            collect_parameter_value() => {}
            trim_unquoted_parameter_value() => {}
            reject_empty_unquoted_value() => {}
            store_parameter_if_valid() => {}
        }}
    }
}

// Failure has no outgoing transitions.
pub proof fn failure_is_terminal(
    pre: mime_parse_automaton::State,
    post: mime_parse_automaton::State,
)
    requires pre.state is Failure,
    ensures !mime_parse_automaton::State::next(pre, post),
{
    if mime_parse_automaton::State::next(pre, post) {
        case_on_next! { pre, post, mime_parse_automaton => {
            check_leading_whitespace() => {}
            collect_type() => {}
            validate_type_and_skip_slash() => {}
            collect_subtype() => {}
            check_subtype_trailing_whitespace() => {}
            validate_subtype() => {}
            create_mime_record() => {}
            enter_loop() => {}
            check_loop_continuation() => {}
            skip_parameter_spaces() => {}
            collect_parameter_name() => {}
            lowercase_parameter_name() => {}
            handle_parameter_name_delimiter() => {}
            check_parameter_value_available() => {}
            collect_parameter_value() => {}
            trim_unquoted_parameter_value() => {}
            reject_empty_unquoted_value() => {}
            store_parameter_if_valid() => {}
        }}
    }
}

} // verus!
