/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. */

//! Verification regressions for the external MIME parsing contract.
//! Expected values were checked by ordinary Rust execution of mime 0.3.17.
//! The parsing specifications are unfinished: the MIME cases require Ok(()).
//! Bind executable accessor results before using them in proof-mode assertions.
//! Compare string contents through their views, not logical reference equality.
//! Failure notes describe the 2026-10-08 run in README.md: "support" failures
//! stop before proof checking; "proof" failures are unproved obligations.
//! "Fidelity" notes record known Rust/model differences; these still require Ok(()).

#[macro_use]
mod common;
use common::*;

test_verify_one_file! {
    #[test] harness_verifies_assertion verus_code! {
        use vstd::prelude::*;

        fn test() {
            assert(1 + 1 == 2);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] harness_detects_assertion_failure verus_code! {
        use vstd::prelude::*;

        fn test() {
            assert(false);
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] harness_distinguishes_type_error verus_code! {
        use vstd::prelude::*;

        fn test() {
            let _: u8 = false;
        }
    } => Err(err) => assert_rust_error(err, "E0308")
}

// Sequence-index triggers remain supported alongside the raw-character trigger.
test_verify_one_file! {
    #[test] sequence_index_trigger verus_code! {
        use vstd::prelude::*;

        broadcast proof fn sequence_index(s: &str, i: int)
            ensures strslice_get_char(s, i) == #[trigger] s@[i],
        {
            vstd::string::axiom_str_literal_get_char(s, i);
        }

        proof fn known_index(s: &str, i: int)
            requires 0 <= i < s@.len(), strslice_get_char(s, i) == '/',
            ensures s@[i] == '/', s@.contains('/'),
        {
            broadcast use sequence_index;
            assert(s@[i] == '/');
        }

        proof fn literal_with_witness() {
            broadcast use sequence_index;
            assert("image/x-icon"@[5] == '/');
            assert("image/x-icon"@.contains('/'));
        }
    } => Ok(())
}

// PR #3196 permits the reverse bridge to fire on revealed literal characters,
// without a caller supplying a sequence index as an existential witness.
test_verify_one_file! {
    #[test] raw_character_trigger verus_code! {
        use vstd::prelude::*;

        broadcast proof fn literal_index(s: &str, i: int)
            ensures #[trigger] strslice_get_char(s, i) == s@[i],
        {
            vstd::string::axiom_str_literal_get_char(s, i);
        }

        proof fn test() {
            broadcast use literal_index;
            assert("image/x-icon"@.contains('/'));
            assert("IMAGE/SVG+XML"@.contains('+'));
        }
    } => Ok(())
}

// Pure-model cases for suffix splitting, independent of the unfinished parser run.
// Use character sequences directly, matching the helper's input type.
// Cases checked against ordinary Rust mime 0.3.17 on 2026-10-12.
test_verify_one_file! {
    #[test] model_subtype_and_suffix_boundaries verus_code! {
        use vstd::prelude::*;
        use crate::mime_api::mime_parse_subtype_and_suffix;

        proof fn test() {
            let empty = Seq::<char>::empty();
            empty.index_of_last_ensures('+');
            assert(mime_parse_subtype_and_suffix(empty) == (empty, None));

            let plain = seq!['h', 't', 'm', 'l'];
            plain.index_of_last_ensures('+');
            assert(mime_parse_subtype_and_suffix(plain) == (plain, None));

            let wildcard = seq!['*'];
            wildcard.index_of_last_ensures('+');
            assert(mime_parse_subtype_and_suffix(wildcard) == (wildcard, None));

            let structured = seq!['s', 'v', 'g', '+', 'x', 'm', 'l'];
            structured.index_of_last_ensures('+');
            assert(mime_parse_subtype_and_suffix(structured)
                =~~= (seq!['s', 'v', 'g'], Some(seq!['x', 'm', 'l'])));

            let multiple = seq!['a', '+', 'b', '+', 'c'];
            multiple.index_of_last_ensures('+');
            assert(mime_parse_subtype_and_suffix(multiple)
                =~~= (seq!['a', '+', 'b'], Some(seq!['c'])));

            let leading = seq!['+', 'j', 's', 'o', 'n'];
            leading.index_of_last_ensures('+');
            assert(mime_parse_subtype_and_suffix(leading) == (leading, None));

            let plus = seq!['+'];
            plus.index_of_last_ensures('+');
            assert(mime_parse_subtype_and_suffix(plus) == (plus, None));

            let leading_and_later = seq!['+', 'j', 's', 'o', 'n', '+', 'x', 'm', 'l'];
            leading_and_later.index_of_last_ensures('+');
            assert(mime_parse_subtype_and_suffix(leading_and_later)
                =~~= (seq!['+', 'j', 's', 'o', 'n'], Some(seq!['x', 'm', 'l'])));

            let trailing = seq!['h', 't', 'm', 'l', '+'];
            trailing.index_of_last_ensures('+');
            assert(mime_parse_subtype_and_suffix(trailing)
                =~~= (seq!['h', 't', 'm', 'l'], Some(seq![])));

            let consecutive = seq!['a', '+', '+'];
            consecutive.index_of_last_ensures('+');
            assert(mime_parse_subtype_and_suffix(consecutive)
                =~~= (seq!['a', '+'], Some(seq![])));

            let two_pluses = seq!['+', '+'];
            two_pluses.index_of_last_ensures('+');
            assert(mime_parse_subtype_and_suffix(two_pluses)
                =~~= (seq!['+'], Some(seq![])));
        }
    } => Ok(())
}

// The icon matcher needs this literal to parse successfully with its canonical view.
test_verify_one_file! {
    #[test] parse_image_x_icon verus_code! {
        use vstd::prelude::*;
        use crate::mime_api::{image_x_icon_identity, view};
        broadcast use crate::mime_api::mime_parse_lemmas;

        fn test() {
            let parsed = "image/x-icon".parse::<mime::Mime>().unwrap();
            assert(ext_equal(view(&parsed).type_, "image"@));
            assert(ext_equal(view(&parsed).subtype, "x-icon"@));
            assert(view(&parsed) == image_x_icon_identity());
        }
    } => Ok(())
}

// A symbolic client uses only the syntax condition, with no bound on input length.
test_verify_one_file! {
    #[test] parse_plain_broadcast_symbolic verus_code! {
        use vstd::prelude::*;
        use crate::mime_api::{mime_parse_plain_input, mime_parse_plain_view, view};
        broadcast use crate::mime_api::mime_parse_lemmas;

        fn test(input: &str) -> (parsed: mime::Mime)
            requires mime_parse_plain_input(input@),
            ensures view(&parsed) == mime_parse_plain_view(input@),
        {
            input.parse::<mime::Mime>().unwrap()
        }
    } => Ok(())
}

// Literal parsing uses the broadcast group without per-call type or suffix hints.
test_verify_one_file! {
    #[test] parse_plain_broadcast_literals verus_code! {
        use vstd::prelude::*;
        use crate::mime_api::{
            application_vnd_ms_fontobject_identity, essence_str_view, image_x_icon_identity, view,
        };
        broadcast use crate::mime_api::mime_parse_lemmas;

        fn long_subtype() {
            let parsed = "application/vnd.ms-fontobject".parse::<mime::Mime>().unwrap();
            assert(view(&parsed) == application_vnd_ms_fontobject_identity());
        }

        fn uppercase() {
            let parsed = "IMAGE/X-ICON".parse::<mime::Mime>().unwrap();
            assert(ext_equal(view(&parsed).type_, "image"@));
            assert(ext_equal(view(&parsed).subtype, "x-icon"@));
            assert(view(&parsed) == image_x_icon_identity());
        }

        fn suffix() {
            let parsed = "IMAGE/SVG+XML".parse::<mime::Mime>().unwrap();
            let type_ = parsed.type_().as_str();
            let subtype = parsed.subtype().as_str();
            let suffix = parsed.suffix().unwrap().as_str();
            assert(ext_equal(type_@, "image"@));
            assert(ext_equal(subtype@, "svg"@));
            assert(ext_equal(suffix@, "xml"@));
            assert(view(&parsed).params == Seq::empty());
        }

        fn last_plus() {
            let parsed = "application/a+b+json".parse::<mime::Mime>().unwrap();
            let subtype = parsed.subtype().as_str();
            let suffix = parsed.suffix().unwrap().as_str();
            assert(ext_equal(subtype@, "a+b"@));
            assert(ext_equal(suffix@, "json"@));
        }

        fn text_track_essence() {
            let parsed = "text/vtt".parse::<mime::Mime>().unwrap();
            assert(ext_equal(essence_str_view(&view(&parsed)), "text/vtt"@));
        }

        fn cache_manifest_essence() {
            let parsed = "text/cache-manifest".parse::<mime::Mime>().unwrap();
            assert(ext_equal(essence_str_view(&view(&parsed)), "text/cache-manifest"@));
        }
    } => Ok(())
}

// Outside this predicate, parsing may still succeed; the plain-input theorem
// makes no claim about parameters, surrounding whitespace, or malformed inputs.
test_verify_one_file! {
    #[test] parse_plain_broadcast_domain verus_code! {
        use vstd::prelude::*;
        use crate::mime_api::mime_parse_plain_input;
        broadcast use crate::mime_api::mime_parse_lemmas;

        proof fn test() {
            assert(mime_parse_plain_input("image/x-icon"@));
            assert(mime_parse_plain_input("IMAGE/SVG+XML"@));
            assert(mime_parse_plain_input("*/*"@));
            assert(!mime_parse_plain_input(""@));
            assert(!mime_parse_plain_input("text"@));
            assert(!mime_parse_plain_input("/plain"@));
            assert(!mime_parse_plain_input("text/"@));
            assert(!mime_parse_plain_input("text//plain"@));
            assert(!mime_parse_plain_input("text/plain; charset=utf-8"@));
            assert(!mime_parse_plain_input(" text/plain"@));
            assert(!mime_parse_plain_input("text/pläin"@));
        }
    } => Ok(())
}

// Execute the parent model on known character sequences. The executable client
// below constrains only its input contents, not the result of parsing.
test_verify_one_file! {
    #[test] model_mime_parse_final_state_plain verus_code! {
        use vstd::prelude::*;
        use crate::mime_api::{
            MimeView, mime_parse_automaton, MimeParseState, ascii_lowercase, collect_code_points,
            mime_parse_done_view, mime_parse_final_state, mime_parse_initialize_properties, mime_parse_run,
            mime_parse_run_one_step,
        };

        proof fn plain_model()
            ensures
                mime_parse_final_state(seq!['t', 'e', 'x', 't', '/', 'h', 't', 'm', 'l']).state
                    == MimeParseState::Done,
                mime_parse_done_view(mime_parse_final_state(
                    seq!['t', 'e', 'x', 't', '/', 'h', 't', 'm', 'l'],
                )) == (MimeView {
                    type_: seq!['t', 'e', 'x', 't'],
                    subtype: seq!['h', 't', 'm', 'l'],
                    suffix: None,
                    params: seq![],
                }),
        {
            hide(mime_parse_run);
            hide(collect_code_points);
            reveal(mime_parse_automaton::State::next);
            reveal(mime_parse_automaton::State::next_by);
            assert(collect_code_points(
                seq!['t', 'e', 'x', 't', '/', 'h', 't', 'm', 'l'],
                0, |c: char| c != '/',
            ) =~~= (seq!['t', 'e', 'x', 't'], 4int)) by (compute_only);
            assert(collect_code_points(
                seq!['t', 'e', 'x', 't', '/', 'h', 't', 'm', 'l'],
                5, |c: char| c != ';',
            ) =~~= (seq!['h', 't', 'm', 'l'], 9int)) by (compute_only);
            assert(ascii_lowercase(seq!['t', 'e', 'x', 't']) =~= seq!['t', 'e', 'x', 't']) by (compute);
            assert(ascii_lowercase(seq!['h', 't', 'm', 'l']) =~= seq!['h', 't', 'm', 'l']) by (compute);
            let input = seq!['t', 'e', 'x', 't', '/', 'h', 't', 'm', 'l'];
            let initial = mime_parse_automaton::take_step::initialize(input);
            mime_parse_initialize_properties(input, initial);
            let s = mime_parse_run_one_step(initial);
            let s = mime_parse_run_one_step(s);
            assert(s.type_ =~= seq!['t', 'e', 'x', 't']);
            assert(s.position == 4);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            assert(s.subtype =~= seq!['h', 't', 'm', 'l']);
            assert(s.position == 9);
            let s = mime_parse_run_one_step(s);
            assert(s.state == MimeParseState::SubtypeTrailingWhitespaceChecked);
            let s = mime_parse_run_one_step(s);
            assert(s.state == MimeParseState::SubtypeValidated);
            let s = mime_parse_run_one_step(s);
            let result = mime_parse_run_one_step(s);
            assert(result.state == MimeParseState::Done);
            assert(result.type_ =~= seq!['t', 'e', 'x', 't']);
            assert(result.subtype =~= seq!['h', 't', 'm', 'l']);
            assert(result.parameters =~= seq![]);
            result.subtype.index_of_last_ensures('+');
        }

        fn test(input: &str)
            requires input@ == seq!['t', 'e', 'x', 't', '/', 'h', 't', 'm', 'l'],
        {
            proof { plain_model(); }
            let parsed = input.parse::<mime::Mime>().unwrap();
            let type_ = parsed.type_().as_str();
            let subtype = parsed.subtype().as_str();
            let suffix = parsed.suffix();
            assert(type_@ == seq!['t', 'e', 'x', 't']);
            assert(subtype@ == seq!['h', 't', 'm', 'l']);
            assert(suffix.is_none());
            assert(crate::mime_api::view(&parsed).params =~= seq![]);
        }
    } => Ok(())
}

// The lowercase and uppercase SVG headers agree between the current automaton
// and Rust mime 0.3.17. This isolates suffix splitting and normalization from
// the intentionally failing charset-value regression below.
test_verify_one_file! {
    #[test] model_mime_parse_final_state_svg verus_code! {
        use vstd::prelude::*;
        use crate::mime_api::{
            MimeView, mime_parse_automaton, MimeParseState, ascii_lowercase,
            collect_code_points, mime_parse_done_view, mime_parse_final_state,
            mime_parse_initialize_properties, mime_parse_run, mime_parse_run_one_step,
        };

        spec fn svg_input(uppercase: bool) -> Seq<char> {
            if uppercase {
                seq!['I', 'M', 'A', 'G', 'E', '/', 'S', 'V', 'G', '+', 'X', 'M', 'L']
            } else {
                seq!['i', 'm', 'a', 'g', 'e', '/', 's', 'v', 'g', '+', 'x', 'm', 'l']
            }
        }

        spec fn expected_svg() -> MimeView {
            MimeView {
                type_: seq!['i', 'm', 'a', 'g', 'e'],
                subtype: seq!['s', 'v', 'g'],
                suffix: Some(seq!['x', 'm', 'l']),
                params: seq![],
            }
        }

        proof fn svg_model(input: Seq<char>)
            requires input == svg_input(false) || input == svg_input(true),
            ensures
                mime_parse_final_state(input).state == MimeParseState::Done,
                mime_parse_done_view(mime_parse_final_state(input)) == expected_svg(),
        {
            hide(mime_parse_run);
            hide(collect_code_points);
            reveal(mime_parse_automaton::State::next);
            reveal(mime_parse_automaton::State::next_by);
            assert(collect_code_points(svg_input(false), 0, |c: char| c != '/')
                =~~= (seq!['i', 'm', 'a', 'g', 'e'], 5int)) by (compute_only);
            assert(collect_code_points(svg_input(true), 0, |c: char| c != '/')
                =~~= (seq!['I', 'M', 'A', 'G', 'E'], 5int)) by (compute_only);
            assert(collect_code_points(svg_input(false), 6, |c: char| c != ';')
                =~~= (seq!['s', 'v', 'g', '+', 'x', 'm', 'l'], 13int)) by (compute_only);
            assert(collect_code_points(svg_input(true), 6, |c: char| c != ';')
                =~~= (seq!['S', 'V', 'G', '+', 'X', 'M', 'L'], 13int)) by (compute_only);
            assert(ascii_lowercase(seq!['i', 'm', 'a', 'g', 'e'])
                =~= seq!['i', 'm', 'a', 'g', 'e']) by (compute);
            assert(ascii_lowercase(seq!['I', 'M', 'A', 'G', 'E'])
                =~= seq!['i', 'm', 'a', 'g', 'e']) by (compute);
            assert(ascii_lowercase(seq!['s', 'v', 'g', '+', 'x', 'm', 'l'])
                =~= seq!['s', 'v', 'g', '+', 'x', 'm', 'l']) by (compute);
            assert(ascii_lowercase(seq!['S', 'V', 'G', '+', 'X', 'M', 'L'])
                =~= seq!['s', 'v', 'g', '+', 'x', 'm', 'l']) by (compute);
            let initial = mime_parse_automaton::take_step::initialize(input);
            mime_parse_initialize_properties(input, initial);
            let s = mime_parse_run_one_step(initial);
            let s = mime_parse_run_one_step(s);
            assert(s.position == 5);
            assert(s.type_ == seq!['i', 'm', 'a', 'g', 'e']
                || s.type_ == seq!['I', 'M', 'A', 'G', 'E']);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            assert(s.position == 13);
            assert(s.subtype == seq!['s', 'v', 'g', '+', 'x', 'm', 'l']
                || s.subtype == seq!['S', 'V', 'G', '+', 'X', 'M', 'L']);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            let result = mime_parse_run_one_step(s);
            assert(result.state == MimeParseState::Done);
            assert(result.type_ =~= seq!['i', 'm', 'a', 'g', 'e']);
            assert(result.subtype =~= seq!['s', 'v', 'g', '+', 'x', 'm', 'l']);
            assert(result.parameters =~= seq![]);
            result.subtype.index_of_last_ensures('+');
            assert(mime_parse_done_view(result).subtype =~= seq!['s', 'v', 'g']);
            assert(mime_parse_done_view(result).suffix =~~= Some(seq!['x', 'm', 'l']));
        }

        fn test(input: &str)
            requires input@ == svg_input(false) || input@ == svg_input(true),
        {
            proof { svg_model(input@); }
            let parsed = input.parse::<mime::Mime>().unwrap();
            let type_ = parsed.type_().as_str();
            let subtype = parsed.subtype().as_str();
            let suffix = parsed.suffix().unwrap().as_str();
            assert(type_@ == seq!['i', 'm', 'a', 'g', 'e']);
            assert(subtype@ == seq!['s', 'v', 'g']);
            assert(suffix@ == seq!['x', 'm', 'l']);
            assert(crate::mime_api::view(&parsed).params =~= seq![]);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] model_mime_parse_final_state_failures verus_code! {
        use vstd::prelude::*;
        use vstd::utf8::{is_ascii_chars_encode_utf8, leading_byte_width_1, leading_byte_width_2};
        use crate::mime_api::{
            mime_parse_automaton, MimeParseError, MimeParseState, collect_code_points,
            collect_code_points_range, is_http_token_code_point, is_http_whitespace,
            mime_invalid_token, mime_parse_final_state, mime_parse_initialize_properties,
            mime_parse_run, mime_parse_run_one_step,
        };

        proof fn check_failure(input: Seq<char>)
            requires input == seq![] || input == seq!['t', 'e', 'x', 't']
                || input == seq!['/', 'h', 't', 'm', 'l']
                || (input.len() > 0 && is_http_whitespace(input[0])),
            ensures mime_parse_final_state(input).state == MimeParseState::Failure(
                if input.len() == 0 || input == seq!['t', 'e', 'x', 't'] {
                    MimeParseError::MissingSlash
                } else {
                    mime_invalid_token(input, 0)
                },
            ),
        {
            hide(mime_parse_run);
            hide(mime_invalid_token);
            reveal_with_fuel(collect_code_points, 5);
            reveal(mime_parse_automaton::State::next);
            reveal(mime_parse_automaton::State::next_by);
            let initial = mime_parse_automaton::take_step::initialize(input);
            mime_parse_initialize_properties(input, initial);
            let s = mime_parse_run_one_step(initial);
            let s = mime_parse_run_one_step(s);
            let result = mime_parse_run_one_step(s);
            assert(result.state is Failure);
        }

        proof fn test() {
            check_failure(seq![]);
            check_failure(seq!['t', 'e', 'x', 't']);
            check_failure(seq!['/', 'h', 't', 'm', 'l']);
            check_failure(" text/html"@);
            check_failure("\ttext/html"@);
            check_failure("\ntext/html"@);
            check_failure("\rtext/html"@);
        }

        // The first non-token byte takes precedence over a later delimiter or EOF.
        proof fn invalid_token(input: Seq<char>)
            requires input == seq!['t', 'e', ' ', 'x', 't'] || input == seq!['t', '/', 'é']
                || input == seq!['t', '/', 'é', ' '],
            ensures mime_parse_final_state(input).state == MimeParseState::Failure(
                MimeParseError::InvalidToken { pos: 2, byte: if input[2] == 'é' { 0xC3 } else { 0x20 } },
            ),
        {
            hide(mime_parse_run);
            hide(collect_code_points);
            hide(mime_invalid_token);
            reveal(mime_parse_automaton::State::next);
            reveal(mime_parse_automaton::State::next_by);
            if input[2] == 'é' {
                collect_code_points_range(input, 0, 1, |c: char| c != '/');
                collect_code_points_range(input, 2, input.len() as int, |c: char| c != ';');
                collect_code_points_range(input, 2, 2, |c: char| is_http_token_code_point(c));
            } else {
                collect_code_points_range(input, 0, 5, |c: char| c != '/');
                collect_code_points_range(input, 0, 2, |c: char| is_http_token_code_point(c));
            }
            let initial = mime_parse_automaton::take_step::initialize(input);
            mime_parse_initialize_properties(input, initial);
            let s = mime_parse_run_one_step(initial);
            let s = mime_parse_run_one_step(s);
            if input[2] == ' ' {
                assert(s.type_[2] == ' ');
            }
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            if input[2] == 'é' {
                assert(s.state == MimeParseState::SubtypeCollected);
                assert(s.type_.len() == 1);
                assert(s.subtype[0] == 'é');
            }
            let s = mime_parse_run_one_step(s);
            if input[2] == 'é' && input.len() == 4 {
                // The space triggers step 8, but the first invalid byte belongs to 'é'.
                assert(s.state == MimeParseState::Failure(mime_invalid_token(input, 2)));
            } else if input[2] == 'é' {
                assert(s.state == MimeParseState::SubtypeTrailingWhitespaceChecked);
            }
            let result = mime_parse_run_one_step(s);
            assert(result.state == MimeParseState::Failure(mime_invalid_token(input, 2)));
            reveal(mime_invalid_token);
            is_ascii_chars_encode_utf8(input.subrange(0, 2));
            assert(leading_byte_width_1(0x20) == 0x20) by (bit_vector);
            assert(leading_byte_width_2(0xE9) == 0xC3) by (bit_vector);
        }

        // A space after the subtype is invalid both at EOF and before a parameter.
        proof fn trailing_subtype_whitespace(input: Seq<char>)
            requires input == "text/html "@ || input == "text/html ;charset=gbk"@
                || input == "text/html \t"@,
            ensures mime_parse_final_state(input).state == MimeParseState::Failure(
                MimeParseError::InvalidToken { pos: 9, byte: b' ' },
            ),
        {
            hide(mime_parse_run);
            hide(collect_code_points);
            hide(mime_invalid_token);
            reveal(mime_parse_automaton::State::next);
            reveal(mime_parse_automaton::State::next_by);
            let end = if input == "text/html \t"@ { 11int } else { 10int };
            collect_code_points_range(input, 0, 4, |c: char| c != '/');
            collect_code_points_range(input, 5, end, |c: char| c != ';');
            collect_code_points_range(input, 5, 9, |c: char| is_http_token_code_point(c));
            let initial = mime_parse_automaton::take_step::initialize(input);
            mime_parse_initialize_properties(input, initial);
            let s = mime_parse_run_one_step(initial);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            assert(s.state == MimeParseState::SubtypeCollected);
            let result = mime_parse_run_one_step(s);
            assert(result.state == MimeParseState::Failure(mime_invalid_token(input, 9)));
            reveal(mime_invalid_token);
            is_ascii_chars_encode_utf8(input.subrange(0, 9));
            assert(leading_byte_width_1(0x20) == b' ') by (bit_vector);
        }
    } => Ok(())
}

// Expected error kinds, byte offsets and byte values observed with mime 0.3.17.
test_verify_one_file! {
    #[test] model_mime_parse_final_state_parameter_errors verus_code! {
        use vstd::prelude::*;
        use vstd::utf8::{is_ascii_chars_encode_utf8, encode_utf8_push, leading_byte_width_1};
        use crate::mime_api::*;

        proof fn after_name(input: Seq<char>) -> (s: mime_parse_automaton::State)
            requires
                input.len() >= 6,
                input.subrange(0, 6) =~= seq!['t', '/', 's', ';', 'a', '='],
            ensures
                s.invariant(), s.input == input, s.position == 5,
                s.state == MimeParseState::ParameterNameLowercased,
                s.parameter_name.len() == 1,
                mime_parse_run(s) == mime_parse_final_state(input),
        {
            hide(mime_parse_run);
            hide(mime_component_error);
            hide(mime_invalid_token);
            hide(collect_code_points);
            reveal(mime_parse_automaton::State::next);
            reveal(mime_parse_automaton::State::next_by);
            collect_code_points_range(input, 0, 1, |c: char| c != '/');
            collect_code_points_range(input, 2, 3, |c: char| c != ';');
            collect_code_points_range(input, 4, 4, |c: char| c == ' ');
            collect_code_points_range(input, 4, 5, |c: char| c != ';' && c != '=');
            assert(input.subrange(4, 5).all(|c: char| is_http_token_code_point(c)));
            let initial = mime_parse_automaton::take_step::initialize(input);
            mime_parse_initialize_properties(input, initial);
            let s = mime_parse_run_one_step(initial);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            mime_parse_run_one_step(s)
        }

        proof fn quoted_error(input: Seq<char>)
            requires
                input == seq!['t', '/', 's', ';', 'a', '=', '"']
                || input == seq!['t', '/', 's', ';', 'a', '=', '"', 'é', '\t', '"'],
            ensures mime_parse_final_state(input).state == MimeParseState::Failure(
                if input.len() == 7 { MimeParseError::MissingQuote }
                else { MimeParseError::InvalidToken { pos: 9, byte: b'\t' } },
            ),
        {
            hide(mime_parse_run);
            hide(mime_component_error);
            hide(mime_invalid_token);
            hide(collect_code_points);
            reveal(mime_parse_automaton::State::next);
            reveal(mime_parse_automaton::State::next_by);
            let s = after_name(input);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            assert(s.state == MimeParseState::ReadyToParseParameterValue);
            assert(s.position == 6);
            collect_http_quoted_string_properties(input, 6, true);
            reveal_with_fuel(http_quoted_string_trace_from, 7);
            let result = mime_parse_run_one_step(s);
            if input.len() == 10 {
                // The TAB is character 8 but byte 9, after a two-byte scalar.
                assert(result.state == MimeParseState::Failure(mime_invalid_token(input, 8)));
                reveal(mime_invalid_token);
                let prefix = input.subrange(0, 7);
                is_ascii_chars_encode_utf8(prefix);
                assert(input.subrange(0, 8) =~= prefix.push('é'));
                encode_utf8_push(prefix, 'é');
                assert(leading_byte_width_1(9) == b'\t') by (bit_vector);
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] model_mime_parse_final_state_parameters verus_code! {
        use vstd::prelude::*;
        broadcast use crate::mime_api::mime_parse_step_correct;
        use crate::mime_api::{
            mime_parse_automaton, MimeParseState, ascii_lowercase, collect_code_points,
            collect_code_points_range, mime_parse_final_state,
            mime_parse_initialize_properties, mime_parse_run, mime_parse_run_one_step, mime_parse_step,
            mime_parse_terminal,
        };

        spec fn sample_input() -> Seq<char> {
            seq!['t', '/', 's', ';', 'a', '=', 'b', ';', 'c', '=', 'd']
        }

        proof fn four_steps(pre: mime_parse_automaton::State) -> (post: mime_parse_automaton::State)
            requires pre.invariant(),
            ensures
                post == mime_parse_step(mime_parse_step(mime_parse_step(mime_parse_step(pre)))),
                post.invariant(),
                mime_parse_run(pre) == mime_parse_run(post),
                mime_parse_terminal(post.state) ==> mime_parse_run(pre) == post,
        {
            hide(mime_parse_run);
            let s = mime_parse_run_one_step(pre);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            mime_parse_run_one_step(s)
        }

        // Step 11.2: skip the entire run of SPACE characters, including at EOF.
        proof fn after_spaces(input: Seq<char>, start: int) -> (s: mime_parse_automaton::State)
            requires
                10 <= start <= input.len(),
                input.subrange(0, 10) =~= seq!['t', 'e', 'x', 't', '/', 'h', 't', 'm', 'l', ';'],
                forall|i: int| 10 <= i < start ==> input[i] == ' ',
                start < input.len() ==> !crate::mime_api::is_http_whitespace(input[start]),
            ensures
                s.invariant(), s.input == input, s.position == start,
                s.state == MimeParseState::ParameterSpacesSkipped,
                s.parameters == Seq::empty(),
                mime_parse_run(s) == mime_parse_final_state(input),
        {
            hide(mime_parse_run);
            hide(collect_code_points);
            hide(ascii_lowercase);
            hide(crate::mime_api::mime_component_error);
            hide(crate::mime_api::mime_invalid_token);
            hide(crate::mime_api::collect_http_quoted_string);
            reveal(mime_parse_automaton::State::next);
            reveal(mime_parse_automaton::State::next_by);
            collect_code_points_range(input, 0, 4, |c: char| c != '/');
            collect_code_points_range(input, 5, 9, |c: char| c != ';');
            collect_code_points_range(input, 10, start, |c: char| c == ' ');
            let initial = mime_parse_automaton::take_step::initialize(input);
            mime_parse_initialize_properties(input, initial);
            let s = four_steps(initial);
            let s = four_steps(s);
            let s = mime_parse_run_one_step(s);
            mime_parse_run_one_step(s)
        }

        proof fn spaces_after_semicolon(input: Seq<char>)
            requires input == "text/html;foo=bar"@ || input == "text/html;  foo=bar"@
                || input == "text/html;"@ || input == "text/html;  "@ || input == "text/html;foo=bar;"@,
            ensures
                mime_parse_final_state(input).state == MimeParseState::Done,
                mime_parse_final_state(input).parameters == if input == "text/html;"@ || input == "text/html;  "@ {
                    seq![]
                } else {
                    seq![("foo"@, "bar"@)]
                },
        {
            hide(mime_parse_run);
            hide(collect_code_points);
            hide(ascii_lowercase);
            hide(crate::mime_api::mime_component_error);
            hide(crate::mime_api::mime_invalid_token);
            hide(crate::mime_api::collect_http_quoted_string);
            reveal(mime_parse_automaton::State::next);
            reveal(mime_parse_automaton::State::next_by);
            let start = if input.len() > 10 && input[10] == ' ' { 12int } else { 10int };
            let end = input.len() as int;
            let s = after_spaces(input, start);
            if start == end {
                collect_code_points_range(input, end, end, |c: char| c != ';' && c != '=');
                crate::mime_api::lemma_ascii_lowercase_identity(input.subrange(end, end));
                let result = four_steps(s);
                assert(result.state == MimeParseState::Done);
                return;
            }
            collect_code_points_range(input, start, start + 3, |c: char| c != ';' && c != '=');
            let value_end = start + 7;
            collect_code_points_range(input, start + 4, value_end, |c: char| c != ';');
            assert(input.subrange(start, start + 3) =~= "foo"@);
            crate::mime_api::lemma_ascii_lowercase_identity("foo"@);
            assert(input.subrange(start + 4, value_end) =~= "bar"@);
            let s = four_steps(s);
            assert(s.state == MimeParseState::ReadyToParseParameterValue);
            assert(s.parameter_name == "foo"@);
            assert(s.position == start + 4);
            let s = four_steps(s);
            let result = if value_end < end {
                // A semicolon after a nonempty value starts a new parameter, not an error.
                assert(s.state == MimeParseState::SemicolonSkipped);
                collect_code_points_range(input, end, end, |c: char| c == ' ');
                collect_code_points_range(input, end, end, |c: char| c != ';' && c != '=');
                crate::mime_api::lemma_ascii_lowercase_identity(input.subrange(end, end));
                four_steps(s)
            } else {
                s
            };
            assert(result.state == MimeParseState::Done);
            assert(result.parameters =~~= seq![("foo"@, "bar"@)]);
        }

        proof fn test() {
            hide(mime_parse_run);
            hide(collect_code_points);
            hide(ascii_lowercase);
            hide(crate::mime_api::mime_component_error);
            hide(crate::mime_api::mime_invalid_token);
            reveal(mime_parse_automaton::State::next);
            reveal(mime_parse_automaton::State::next_by);
            assert(collect_code_points(sample_input(), 0, |c: char| c != '/')
                =~~= (seq!['t'], 1int)) by (compute_only);
            assert(collect_code_points(sample_input(), 2, |c: char| c != ';')
                =~~= (seq!['s'], 3int)) by (compute_only);
            assert(collect_code_points(sample_input(), 4, |c: char| c == '\u{0020}')
                =~~= (seq![], 4int)) by (compute_only);
            assert(collect_code_points(sample_input(), 8, |c: char| c == '\u{0020}')
                =~~= (seq![], 8int)) by (compute_only);
            assert(collect_code_points(sample_input(), 4, |c: char| c != ';' && c != '=')
                =~~= (seq!['a'], 5int)) by (compute_only);
            assert(collect_code_points(sample_input(), 8, |c: char| c != ';' && c != '=')
                =~~= (seq!['c'], 9int)) by (compute_only);
            assert(collect_code_points(sample_input(), 6, |c: char| c != ';')
                =~~= (seq!['b'], 7int)) by (compute_only);
            assert(collect_code_points(sample_input(), 10, |c: char| c != ';')
                =~~= (seq!['d'], 11int)) by (compute_only);
            assert(ascii_lowercase(seq!['t']) =~= seq!['t']) by (compute);
            assert(ascii_lowercase(seq!['s']) =~= seq!['s']) by (compute);
            assert(ascii_lowercase(seq!['a']) =~= seq!['a']) by (compute);
            assert(ascii_lowercase(seq!['c']) =~= seq!['c']) by (compute);
            let input = sample_input();
            let initial = mime_parse_automaton::take_step::initialize(input);
            mime_parse_initialize_properties(input, initial);
            let s = four_steps(initial);
            assert(s.state == MimeParseState::SubtypeCollected);
            assert(s.position == 3);
            assert(s.subtype =~= seq!['s']);
            let s = mime_parse_run_one_step(s);
            assert(s.state == MimeParseState::SubtypeTrailingWhitespaceChecked);
            let s = four_steps(s);
            assert(s.state == MimeParseState::SemicolonSkipped);
            assert(s.position == 4);
            let s = four_steps(s);
            assert(s.state == MimeParseState::AwaitingParameterValue);
            assert(s.position == 6);
            let s = four_steps(s);
            assert(s.state == MimeParseState::LoopHead);
            assert(s.parameters =~~= seq![(seq!['a'], seq!['b'])]);
            let s = four_steps(s);
            assert(s.state == MimeParseState::ParameterNameLowercased);
            assert(s.position == 9);
            let s = four_steps(s);
            assert(s.state == MimeParseState::UnquotedParameterValueTrimmed);
            assert(s.position == 11);
            assert(s.parameter_name =~= seq!['c']);
            assert(s.parameter_value =~= seq!['d']);
            assert(s.parameters =~~= seq![(seq!['a'], seq!['b'])]);
            assert(s.parameters[0].0 != s.parameter_name) by {
                assert(s.parameters[0].0[0] == 'a');
                assert(s.parameter_name[0] == 'c');
            }
            let result = four_steps(s);
            assert(result.state == MimeParseState::Done);
            assert(result.position == input.len());
            assert(result.type_ =~= seq!['t']);
            assert(result.subtype =~= seq!['s']);
            assert(result.parameters =~~= seq![(seq!['a'], seq!['b']), (seq!['c'], seq!['d'])]);
            assert(mime_parse_final_state(input) == result);
        }
    } => Ok(())
}

// FIXME: (proof): `mime_parse_requires`, the Ok guarantee for unwrap, and the
// general component relation are unfinished; the component assertions fail.
test_verify_one_file! {
    #[test] parse_plain_mime verus_code! {
        use vstd::prelude::*;

        fn test() {
            let mime = "text/html".parse::<mime::Mime>().unwrap();
            let type_ = mime.type_().as_str();
            let subtype = mime.subtype().as_str();
            let suffix = mime.suffix();
            let essence = mime.essence_str();
            assert(type_@ == "text"@);
            assert(subtype@ == "html"@);
            assert(suffix.is_none());
            assert(essence@ == "text/html"@);
            let ghost mime_view = crate::mime_api::view(&mime);
            assert(mime_view.params =~= seq![]);
        }
    } => Ok(())
}

// FIXME: (fidelity, 2026-10-13): Rust lowercases charset values to "utf-8";
// the current automaton stores the original "UTF-8" value. Keep the Rust result
// and Ok(()) expectation so this remains a failing regression until corrected.
test_verify_one_file! {
    #[test] parse_normalized_suffix_and_charset verus_code! {
        use vstd::prelude::*;

        fn test() {
            let mime = "IMAGE/SVG+XML;CHARSET=UTF-8".parse::<mime::Mime>().unwrap();
            let type_ = mime.type_().as_str();
            let subtype = mime.subtype().as_str();
            let suffix = mime.suffix().unwrap().as_str();
            let essence = mime.essence_str();
            assert(type_@ == "image"@);
            assert(subtype@ == "svg"@);
            assert(suffix@ == "xml"@);
            assert(essence@ == "image/svg+xml"@);
            let ghost mime_view = crate::mime_api::view(&mime);
            assert(mime_view.params =~= seq![("charset"@, "utf-8"@)]);
        }
    } => Ok(())
}

// FIXME: (proof): Parse/unwrap requirements and the lowercase-result component
// assertions are unproved under the current general parsing contract.
test_verify_one_file! {
    #[test] parse_type_and_subtype_in_ascii_lowercase verus_code! {
        use vstd::prelude::*;

        fn test() {
            let mime = "TEXT/HTML".parse::<mime::Mime>().unwrap();
            let type_ = mime.type_().as_str();
            let subtype = mime.subtype().as_str();
            let suffix = mime.suffix();
            let essence = mime.essence_str();
            assert(type_@ == "text"@);
            assert(subtype@ == "html"@);
            assert(suffix.is_none());
            assert(essence@ == "text/html"@);
            let ghost mime_view = crate::mime_api::view(&mime);
            assert(mime_view.params =~= seq![]);
        }
    } => Ok(())
}

// FIXME: (proof): Parse/unwrap and suffix unwrap requirements are unproved;
// the contract does not establish the base-subtype/suffix decomposition.
test_verify_one_file! {
    #[test] parse_structured_suffix verus_code! {
        use vstd::prelude::*;

        fn test() {
            let mime = "image/svg+xml".parse::<mime::Mime>().unwrap();
            let type_ = mime.type_().as_str();
            let subtype = mime.subtype().as_str();
            let suffix = mime.suffix().unwrap().as_str();
            let essence = mime.essence_str();
            assert(type_@ == "image"@);
            assert(subtype@ == "svg"@);
            assert(suffix@ == "xml"@);
            assert(essence@ == "image/svg+xml"@);
            let ghost mime_view = crate::mime_api::view(&mime);
            assert(mime_view.params =~= seq![]);
        }
    } => Ok(())
}

// FIXME: (proof): Parse/unwrap requirements and component assertions are unproved,
// including lowercase parameter names with case-preserved non-charset values.
test_verify_one_file! {
    #[test] parse_parameter_names_in_lowercase_preserving_other_values verus_code! {
        use vstd::prelude::*;

        fn test() {
            let mime = "multipart/form-data;BOUNDARY=AbC123;Foo=MiXeD".parse::<mime::Mime>().unwrap();
            let type_ = mime.type_().as_str();
            let subtype = mime.subtype().as_str();
            let suffix = mime.suffix();
            let essence = mime.essence_str();
            assert(type_@ == "multipart"@);
            assert(subtype@ == "form-data"@);
            assert(suffix.is_none());
            assert(essence@ == "multipart/form-data"@);
            let ghost mime_view = crate::mime_api::view(&mime);
            assert(mime_view.params =~= seq![("boundary"@, "AbC123"@), ("foo"@, "MiXeD"@)]);
        }
    } => Ok(())
}

// FIXME: (proof): Parse/unwrap requirements and the component/parameter-sequence
// assertions are unproved; the general parsing-result relation is unfinished.
test_verify_one_file! {
    #[test] parse_multiple_unquoted_parameters verus_code! {
        use vstd::prelude::*;

        fn test() {
            let mime = "text/html;foo=ab;bar=cd".parse::<mime::Mime>().unwrap();
            let type_ = mime.type_().as_str();
            let subtype = mime.subtype().as_str();
            let suffix = mime.suffix();
            let essence = mime.essence_str();
            assert(type_@ == "text"@);
            assert(subtype@ == "html"@);
            assert(suffix.is_none());
            assert(essence@ == "text/html"@);
            let ghost mime_view = crate::mime_api::view(&mime);
            assert(mime_view.params =~= seq![("foo"@, "ab"@), ("bar"@, "cd"@)]);
        }
    } => Ok(())
}

// FIXME: (proof): Parse/unwrap requirements and the returned components are unproved;
// FromStr is not yet connected to the quoted-value model.
test_verify_one_file! {
    #[test] parse_quoted_parameter verus_code! {
        use vstd::prelude::*;

        fn test() {
            let mime = r#"text/html;foo="ab""#.parse::<mime::Mime>().unwrap();
            let type_ = mime.type_().as_str();
            let subtype = mime.subtype().as_str();
            let suffix = mime.suffix();
            let essence = mime.essence_str();
            assert(type_@ == "text"@);
            assert(subtype@ == "html"@);
            assert(suffix.is_none());
            assert(essence@ == "text/html"@);
            let ghost mime_view = crate::mime_api::view(&mime);
            assert(mime_view.params =~= seq![("foo"@, "ab"@)]);
        }
    } => Ok(())
}

// FIXME: (proof): Parse/unwrap requirements and the component assertions fail;
// FromStr does not yet establish the observed one-quote parameter value.
test_verify_one_file! {
    #[test] parse_triple_quote_as_one_quote verus_code! {
        use vstd::prelude::*;

        fn test() {
            let mime = r#"text/html;foo=""""#.parse::<mime::Mime>().unwrap();
            let type_ = mime.type_().as_str();
            let subtype = mime.subtype().as_str();
            let suffix = mime.suffix();
            let essence = mime.essence_str();
            assert(type_@ == "text"@);
            assert(subtype@ == "html"@);
            assert(suffix.is_none());
            assert(essence@ == "text/html"@);
            let ghost mime_view = crate::mime_api::view(&mime);
            assert(mime_view.params =~= seq![("foo"@, "\""@)]);
        }
    } => Ok(())
}

// FIXME: (proof): Parse/unwrap requirements and the component assertions fail;
// the contract does not establish preservation of the quoted backslash.
test_verify_one_file! {
    #[test] parse_backslash_as_ordinary_quoted_data verus_code! {
        use vstd::prelude::*;

        fn test() {
            let mime = r#"text/html;foo="a\b""#.parse::<mime::Mime>().unwrap();
            let type_ = mime.type_().as_str();
            let subtype = mime.subtype().as_str();
            let suffix = mime.suffix();
            let essence = mime.essence_str();
            assert(type_@ == "text"@);
            assert(subtype@ == "html"@);
            assert(suffix.is_none());
            assert(essence@ == "text/html"@);
            let ghost mime_view = crate::mime_api::view(&mime);
            assert(mime_view.params =~= seq![("foo"@, r"a\b"@)]);
        }
    } => Ok(())
}

// FIXME: (proof): Parse/unwrap requirements and the result sequence are unproved;
// FromStr does not yet relate quoted scanning and subsequent parameters to its result.
test_verify_one_file! {
    #[test] parse_quoted_semicolon_and_following_parameter verus_code! {
        use vstd::prelude::*;

        fn test() {
            let mime = r#"text/html;foo="a;b";bar=c"#.parse::<mime::Mime>().unwrap();
            let type_ = mime.type_().as_str();
            let subtype = mime.subtype().as_str();
            let suffix = mime.suffix();
            let essence = mime.essence_str();
            assert(type_@ == "text"@);
            assert(subtype@ == "html"@);
            assert(suffix.is_none());
            assert(essence@ == "text/html"@);
            let ghost mime_view = crate::mime_api::view(&mime);
            assert(mime_view.params =~= seq![("foo"@, "a;b"@), ("bar"@, "c"@)]);
        }
    } => Ok(())
}

// Shared proofs for the quoted-value clients below. Cursor offsets count chars,
// including when the preceding parameter contains a multibyte UTF-8 scalar.
const QUOTED_PARAMETER_PROOFS: &str = verus_code! {
    use vstd::prelude::*;
    use crate::mime_api::*;

    proof fn html_parameters(input: Seq<char>) -> (s: mime_parse_automaton::State)
        requires
            input.len() >= 10,
            input.subrange(0, 10) =~= seq!['t', 'e', 'x', 't', '/', 'h', 't', 'm', 'l', ';'],
        ensures
            s.invariant(), s.input == input, s.position == 9,
            s.state == MimeParseState::LoopHead, s.parameters == seq![],
            s.type_ == "text"@, s.subtype == "html"@,
            mime_parse_run(s) == mime_parse_final_state(input),
    {
        hide(mime_parse_run);
        hide(collect_code_points);
        hide(mime_component_error);
        hide(mime_invalid_token);
        reveal(mime_parse_automaton::State::next);
        reveal(mime_parse_automaton::State::next_by);
        collect_code_points_range(input, 0, 4, |c: char| c != '/');
        collect_code_points_range(input, 5, 9, |c: char| c != ';');
        assert(ascii_lowercase(input.subrange(0, 4)) =~= "text"@);
        assert(ascii_lowercase(input.subrange(5, 9)) =~= "html"@);
        let initial = mime_parse_automaton::take_step::initialize(input);
        mime_parse_initialize_properties(input, initial);
        let s = mime_parse_run_one_step(initial);
        let s = mime_parse_run_one_step(s);
        let s = mime_parse_run_one_step(s);
        let s = mime_parse_run_one_step(s);
        let s = mime_parse_run_one_step(s);
        let s = mime_parse_run_one_step(s);
        let s = mime_parse_run_one_step(s);
        mime_parse_run_one_step(s)
    }

    proof fn before_quote(s: mime_parse_automaton::State, name: Seq<char>)
        -> (post: mime_parse_automaton::State)
        requires
            s.invariant(), s.state == MimeParseState::LoopHead,
            s.position + name.len() + 2 < s.input.len(),
            s.input[s.position] == ';',
            s.input.subrange(s.position + 1, s.position + 1 + name.len()) =~= name,
            name.len() > 0, name.all(|c: char| is_http_token_code_point(c) && !('A' <= c && c <= 'Z')),
            s.input[s.position + 1 + name.len()] == '=',
            s.input[s.position + 2 + name.len()] == '"',
        ensures
            post.invariant(), post.input == s.input, post.position == s.position + name.len() + 2,
            post.state == MimeParseState::ReadyToParseParameterValue, post.parameter_name == name,
            post.type_ == s.type_, post.subtype == s.subtype, post.parameters == s.parameters,
            mime_parse_run(post) == mime_parse_run(s),
    {
        hide(mime_parse_run);
        hide(collect_code_points);
        hide(mime_component_error);
        hide(mime_invalid_token);
        reveal(mime_parse_automaton::State::next);
        reveal(mime_parse_automaton::State::next_by);
        let start = s.position + 1;
        assert(s.input[start] == name[0]);
        assert forall|i: int| start <= i < start + name.len() implies
            is_http_token_code_point(#[trigger] s.input[i]) by {
            assert(s.input[i] == name[i - start]);
        }
        collect_code_points_range(s.input, start, start, |c: char| c == ' ');
        collect_code_points_range(s.input, start, start + name.len(), |c: char| c != ';' && c != '=');
        lemma_ascii_lowercase_identity(name);
        let s = mime_parse_run_one_step(s);
        let s = mime_parse_run_one_step(s);
        let s = mime_parse_run_one_step(s);
        let s = mime_parse_run_one_step(s);
        let s = mime_parse_run_one_step(s);
        mime_parse_run_one_step(s)
    }

    // Scan the accepted prefix once, stopping just before the closing quote or bad character.
    proof fn quoted_prefix(input: Seq<char>, quote: int, end: int)
        -> (s: http_quoted_string_automaton::State)
        requires
            0 <= quote < end <= input.len(), input[quote] == '"',
            forall|i: int| quote < i < end ==>
                is_rust_quoted_value_char(#[trigger] input[i]) && input[i] != '"',
        ensures
            s.state == HttpQuotedStringState::ReadingValue, s.input == input,
            s.position_start == quote, s.position == end, s.value == input.subrange(quote + 1, end),
            collect_http_quoted_string(input, quote, true)
                == http_quoted_string_output(http_quoted_string_trace_from(s).last(), true),
        decreases end - quote,
    {
        // Check, append and advance take three transitions per character.
        reveal_with_fuel(http_quoted_string_trace_from, 4);
        if end == quote + 1 {
            collect_http_quoted_string_properties(input, quote, true);
            assert(input.subrange(quote + 1, end) =~= seq![]);
            http_quoted_string_step(http_quoted_string_initial_state(input, quote))
        } else {
            let pre = quoted_prefix(input, quote, end - 1);
            let ready = http_quoted_string_step(pre);
            let appended = http_quoted_string_step(ready);
            let s = http_quoted_string_step(appended);
            assert(s.value =~= input.subrange(quote + 1, end));
            s
        }
    }
};

const QUOTED_VALUE_SUCCESS: &str = verus_code! {
    proof fn store_quoted(s: mime_parse_automaton::State, value: Seq<char>)
        -> (post: mime_parse_automaton::State)
        requires
            s.invariant(), s.state == MimeParseState::ReadyToParseParameterValue,
            s.parameter_name.len() > 0, s.parameter_name.all(|c: char| is_http_token_code_point(c)),
            forall|i: int| 0 <= i < s.parameters.len() ==> (#[trigger] s.parameters[i]).0 != s.parameter_name,
            value.len() > 0, value.all(|c: char| is_rust_quoted_value_char(c) && c != '"'),
            s.position + value.len() + 2 <= s.input.len(),
            s.input[s.position] == '"', s.input[s.position + value.len() + 1] == '"',
            s.input.subrange(s.position + 1, s.position + 1 + value.len()) =~= value,
            s.position + value.len() + 2 < s.input.len() ==> s.input[s.position + value.len() + 2] == ';',
        ensures
            post.invariant(), post.input == s.input, post.position == s.position + value.len() + 2,
            post.state == MimeParseState::LoopHead, post.type_ == s.type_, post.subtype == s.subtype,
            post.parameters == s.parameters.push((s.parameter_name, value)),
            mime_parse_run(post) == mime_parse_run(s),
    {
        hide(mime_parse_run);
        hide(mime_invalid_token);
        hide(mime_component_error);
        reveal(mime_parse_automaton::State::next);
        reveal(mime_parse_automaton::State::next_by);
        let end = s.position + value.len() + 2;
        assert(collect_http_quoted_string(s.input, s.position, true) == Ok((value, end))) by {
            assert forall|i: int| s.position < i < end - 1 implies
                is_rust_quoted_value_char(#[trigger] s.input[i]) && s.input[i] != '"' by {
                assert(s.input[i] == value[i - s.position - 1]);
            }
            quoted_prefix(s.input, s.position, end - 1);
            reveal_with_fuel(http_quoted_string_trace_from, 4);
        }
        let collected = mime_parse_run_one_step(s);
        assert(collected.state == MimeParseState::QuotedParameterValueCollected);
        mime_parse_run_one_step(collected)
    }

    proof fn finish_html(s: mime_parse_automaton::State)
        requires
            s.invariant(), s.state == MimeParseState::LoopHead, s.position == s.input.len(),
            s.type_ == "text"@, s.subtype == "html"@,
        ensures
            mime_parse_run(s).state == MimeParseState::Done,
            mime_parse_done_view(mime_parse_run(s)) == (MimeView {
                type_: "text"@, subtype: "html"@, suffix: None, params: s.parameters,
            }),
    {
        hide(mime_parse_run);
        reveal(mime_parse_automaton::State::next);
        reveal(mime_parse_automaton::State::next_by);
        let result = mime_parse_run_one_step(s);
        result.subtype.index_of_last_ensures('+');
    }
};

// FIXME: (fidelity, 2026-10-13): Rust retains this Unicode quoted value. The
// automaton's parent value check rejects code points above U+00FF and drops foo.
// Keep the Rust value and Ok(()) expectation for the later manual correction.
// Step 11.10 now uses the same character predicate as the Rust quoted-value collector.
test_verify_one_file! {
    #[test] parse_unicode_quoted_value &format!("{QUOTED_PARAMETER_PROOFS}{QUOTED_VALUE_SUCCESS}{}", verus_code! {
        fn test() {
            proof {
                let s = html_parameters(r#"text/html;foo="é🦀""#@);
                let s = before_quote(s, "foo"@);
                let s = store_quoted(s, "é🦀"@);
                finish_html(s);
            }
            let mime = r#"text/html;foo="é🦀""#.parse::<mime::Mime>().unwrap();
            let type_ = mime.type_().as_str();
            let subtype = mime.subtype().as_str();
            let suffix = mime.suffix();
            let essence = mime.essence_str();
            assert(type_@ == "text"@);
            assert(subtype@ == "html"@);
            assert(suffix.is_none());
            assert(essence@ == "text/html"@);
            let ghost mime_view = crate::mime_api::view(&mime);
            assert(mime_view.params =~= seq![("foo"@, "é🦀"@)]);
        }
    }) => Ok(())
}

// FIXME: (proof): Parse/unwrap requirements and both parameter values are unproved;
// the general FromStr result relation is unfinished.
// The proof now resumes at the semicolon after the multibyte value and checks both entries.
test_verify_one_file! {
    #[test] parse_parameter_after_unicode_value &format!("{QUOTED_PARAMETER_PROOFS}{QUOTED_VALUE_SUCCESS}{}", verus_code! {
        fn test() {
            proof {
                let s = html_parameters(r#"text/html;pre="é";foo="ab""#@);
                let s = before_quote(s, "pre"@);
                let s = store_quoted(s, "é"@);
                let s = before_quote(s, "foo"@);
                let s = store_quoted(s, "ab"@);
                finish_html(s);
            }
            let mime = r#"text/html;pre="é";foo="ab""#.parse::<mime::Mime>().unwrap();
            let type_ = mime.type_().as_str();
            let subtype = mime.subtype().as_str();
            let suffix = mime.suffix();
            let essence = mime.essence_str();
            assert(type_@ == "text"@);
            assert(subtype@ == "html"@);
            assert(suffix.is_none());
            assert(essence@ == "text/html"@);
            let ghost mime_view = crate::mime_api::view(&mime);
            assert(mime_view.params =~= seq![("pre"@, "é"@), ("foo"@, "ab"@)]);
        }
    }) => Ok(())
}

// FIXME: (fidelity, 2026-10-13): Rust retains both duplicate entries in order;
// the automaton's name_is_absent check discards the second one. Keep both entries
// in the expected view and require Ok(()). Parameter-entry/API bridging is also pending.
test_verify_one_file! {
    #[test] parse_duplicate_parameter_lookup verus_code! {
        use vstd::prelude::*;

        fn test() {
            let mime = "text/html;foo=first;FOO=second".parse::<mime::Mime>().unwrap();
            let type_ = mime.type_().as_str();
            let subtype = mime.subtype().as_str();
            let suffix = mime.suffix();
            let essence = mime.essence_str();
            assert(type_@ == "text"@);
            assert(subtype@ == "html"@);
            assert(suffix.is_none());
            assert(essence@ == "text/html"@);
            // Rust params() retains both entries; get_param observes the first.
            let ghost mime_view = crate::mime_api::view(&mime);
            assert(mime_view.params =~~= seq![("foo"@, "first"@), ("foo"@, "second"@)]);
            let first = mime.get_param("foo").unwrap().as_str();
            assert(first@ == "first"@);
        }
    } => Ok(())
}

// FIXME: (fidelity, 2026-10-13): Rust retains ("foo", "") at EOF; the current
// automaton reaches Done without storing that entry. Keep the Rust expectation.
// Step 11.6 now stores the empty value before entering Done.
test_verify_one_file! {
    #[test] parse_empty_unquoted_value_at_end verus_code! {
        use vstd::prelude::*;
        use crate::mime_api::*;

        proof fn empty_value_at_eof(input: Seq<char>)
            requires input == "text/html;foo="@ || input == "text/html;FOO="@,
            ensures
                mime_parse_final_state(input).state == MimeParseState::Done,
                mime_parse_done_view(mime_parse_final_state(input)) == (MimeView {
                    type_: "text"@, subtype: "html"@, suffix: None,
                    params: seq![("foo"@, ""@)],
                }),
        {
            hide(mime_parse_run);
            hide(collect_code_points);
            hide(mime_component_error);
            hide(mime_invalid_token);
            hide(collect_http_quoted_string);
            reveal(mime_parse_automaton::State::next);
            reveal(mime_parse_automaton::State::next_by);
            collect_code_points_range(input, 0, 4, |c: char| c != '/');
            collect_code_points_range(input, 5, 9, |c: char| c != ';');
            collect_code_points_range(input, 10, 10, |c: char| c == ' ');
            collect_code_points_range(input, 10, 13, |c: char| c != ';' && c != '=');
            assert(ascii_lowercase(input.subrange(0, 4)) =~= "text"@);
            assert(ascii_lowercase(input.subrange(5, 9)) =~= "html"@);
            assert(ascii_lowercase(input.subrange(10, 13)) =~= "foo"@);
            let initial = mime_parse_automaton::take_step::initialize(input);
            mime_parse_initialize_properties(input, initial);
            let s = mime_parse_run_one_step(initial);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            assert(s.state == MimeParseState::SemicolonSkipped);
            assert(s.position == 10);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            assert(s.state == MimeParseState::AwaitingParameterValue);
            assert(s.position == input.len());
            let state = mime_parse_run_one_step(s);
            assert(state.state == MimeParseState::Done);
            assert(state.parameters =~~= seq![("foo"@, ""@)]);
            state.subtype.index_of_last_ensures('+');
        }

        fn test() {
            proof { empty_value_at_eof("text/html;foo="@); }
            let mime = "text/html;foo=".parse::<mime::Mime>().unwrap();
            let type_ = mime.type_().as_str();
            let subtype = mime.subtype().as_str();
            let suffix = mime.suffix();
            let essence = mime.essence_str();
            assert(type_@ == "text"@);
            assert(subtype@ == "html"@);
            assert(suffix.is_none());
            assert(essence@ == "text/html"@);
            let ghost mime_view = crate::mime_api::view(&mime);
            assert(mime_view.params =~= seq![("foo"@, ""@)]);
        }
    } => Ok(())
}

// FIXME: (proof): Parse/unwrap requirements and components are unproved, including
// the literal leading '+' subtype and absence of a separate suffix.
test_verify_one_file! {
    #[test] parse_leading_plus_without_suffix verus_code! {
        use vstd::prelude::*;

        fn test() {
            let mime = "application/+json".parse::<mime::Mime>().unwrap();
            let type_ = mime.type_().as_str();
            let subtype = mime.subtype().as_str();
            let suffix = mime.suffix();
            let essence = mime.essence_str();
            assert(type_@ == "application"@);
            assert(subtype@ == "+json"@);
            assert(suffix.is_none());
            assert(essence@ == "application/+json"@);
            let ghost mime_view = crate::mime_api::view(&mime);
            assert(mime_view.params =~= seq![]);
        }
    } => Ok(())
}

// FIXME: (proof): Parse/unwrap and suffix unwrap requirements are unproved;
// the contract does not establish splitting at the last non-leading '+'.
test_verify_one_file! {
    #[test] parse_suffix_after_last_plus verus_code! {
        use vstd::prelude::*;

        fn test() {
            let mime = "application/a+b+c".parse::<mime::Mime>().unwrap();
            let type_ = mime.type_().as_str();
            let subtype = mime.subtype().as_str();
            let suffix = mime.suffix().unwrap().as_str();
            let essence = mime.essence_str();
            assert(type_@ == "application"@);
            assert(subtype@ == "a+b"@);
            assert(suffix@ == "c"@);
            assert(essence@ == "application/a+b+c"@);
            let ghost mime_view = crate::mime_api::view(&mime);
            assert(mime_view.params =~= seq![]);
        }
    } => Ok(())
}

// FIXME: (proof): Each parse precondition and Err assertion is unproved;
// the current contract does not characterize these malformed inputs.
test_verify_one_file! {
    #[test] rejects_missing_or_invalid_type verus_code! {
        use vstd::prelude::*;

        fn test() {
            let empty = "".parse::<mime::Mime>();
            assert(empty.is_err());
            let no_slash = "text".parse::<mime::Mime>();
            assert(no_slash.is_err());
            let no_type = "/html".parse::<mime::Mime>();
            assert(no_type.is_err());
            let invalid_token = "te xt/html".parse::<mime::Mime>();
            assert(invalid_token.is_err());
        }
    } => Ok(())
}

// Step 9: mime 0.3.17 accepts an empty subtype only at EOF.
// This is outside the sufficient success domain of mime_parse_plain_input.
test_verify_one_file! {
    #[test] parse_empty_subtype_at_eof verus_code! {
        use vstd::prelude::*;
        use vstd::utf8::{is_ascii_chars_encode_utf8, leading_byte_width_1};
        use crate::mime_api::*;

        fn test() {
            broadcast use mime_parse_step_correct;
            let result = "text/".parse::<mime::Mime>();
            let ghost input = "text/"@;
            let ghost state = mime_parse_final_state(input);
            let ghost expected = MimeView {
                type_: "text"@,
                subtype: ""@,
                suffix: None,
                params: seq![],
            };
            proof {
                reveal(mime_parse_automaton::State::next);
                reveal(mime_parse_automaton::State::next_by);
                reveal_with_fuel(mime_parse_run, 9);
                reveal_with_fuel(collect_code_points, 6);
                let initial = mime_parse_automaton::take_step::initialize(input);
                mime_parse_initialize_properties(input, initial);
                assert(state.state == MimeParseState::Done);
                assert(state.type_ =~= "text"@);
                assert(state.subtype =~= ""@);
                state.subtype.index_of_last_ensures('+');
                assert(mime_parse_done_view(state) == expected);
            }
            assert(match result {
                Ok(mt) => view(&mt) == expected,
                Err(_) => false,
            });
        }

        proof fn reject_empty_subtype_before_semicolon(input: Seq<char>)
            requires input == "text/;"@ || input == "text/;foo=bar"@,
            ensures mime_parse_final_state(input).state == MimeParseState::Failure(
                MimeParseError::InvalidToken { pos: 5, byte: b';' },
            ),
        {
            broadcast use mime_parse_step_correct;
            reveal(mime_parse_automaton::State::next);
            reveal(mime_parse_automaton::State::next_by);
            reveal_with_fuel(mime_parse_run, 7);
            reveal_with_fuel(collect_code_points, 5);
            let initial = mime_parse_automaton::take_step::initialize(input);
            mime_parse_initialize_properties(input, initial);
            is_ascii_chars_encode_utf8(input.subrange(0, 5));
            assert(leading_byte_width_1(0x3B) == b';') by (bit_vector);
        }
    } => Ok(())
}

// Expected diagnostics observed with mime 0.3.17. Give each input its own
// verification function so one failing assertion cannot mask the next case.
macro_rules! parameter_error_cases {
    ($suite:ident, $($case:ident: $input:literal => $expected:expr,)+) => {
        test_verify_one_file! {
            #[test] $suite verus_code! {
                use vstd::prelude::*;
                use vstd::utf8::{
                    is_ascii_chars_encode_utf8, leading_byte_width_1, leading_byte_width_2, leading_byte_width_4,
                };
                use crate::mime_api::*;
                use crate::mime_api::MimeParseError::{InvalidToken, MissingEqual};

                // Connect each run to the opaque final state at the common "text/html;" prefix.
                proof fn after_semicolon(input: Seq<char>) -> (s: mime_parse_automaton::State)
                    requires
                        input.len() >= 10,
                        ext_equal(input.subrange(0, 10), seq!['t', 'e', 'x', 't', '/', 'h', 't', 'm', 'l', ';']),
                    ensures
                        s.invariant(), s.input == input, s.position == 10,
                        s.state == MimeParseState::SemicolonSkipped,
                        mime_parse_run(s) == mime_parse_final_state(input),
                {
                    hide(mime_parse_run);
                    hide(collect_code_points);
                    hide(mime_invalid_token);
                    hide(mime_component_error);
                    reveal(mime_parse_automaton::State::next);
                    reveal(mime_parse_automaton::State::next_by);
                    collect_code_points_range(input, 0, 4, |c: char| c != '/');
                    collect_code_points_range(input, 5, 9, |c: char| c != ';');
                    let initial = mime_parse_automaton::take_step::initialize(input);
                    mime_parse_initialize_properties(input, initial);
                    let s = mime_parse_run_one_step(initial);
                    let s = mime_parse_run_one_step(s);
                    let s = mime_parse_run_one_step(s);
                    let s = mime_parse_run_one_step(s);
                    let s = mime_parse_run_one_step(s);
                    let s = mime_parse_run_one_step(s);
                    let s = mime_parse_run_one_step(s);
                    let s = mime_parse_run_one_step(s);
                    mime_parse_run_one_step(s)
                }

                // Continue from the value's start without unfolding the earlier name checks again.
                proof fn invalid_unquoted_value(s: mime_parse_automaton::State, bad: int)
                    requires
                        s.invariant(), s.state == MimeParseState::ReadyToParseParameterValue,
                        s.position <= bad < s.input.len(), s.input[s.position] != '"',
                        forall|i: int| imply(s.position <= i < bad, is_http_token_code_point(#[trigger] s.input[i])),
                        !is_http_token_code_point(s.input[bad]),
                        forall|i: int| imply(s.position <= i < s.input.len(), s.input[i] != ';'),
                    ensures
                        mime_parse_run(s).state == MimeParseState::Failure(mime_invalid_token(s.input, bad)),
                {
                    hide(mime_parse_run);
                    hide(collect_code_points);
                    hide(mime_invalid_token);
                    reveal(mime_parse_automaton::State::next);
                    reveal(mime_parse_automaton::State::next_by);
                    collect_code_points_range(s.input, s.position, s.input.len() as int, |c: char| c != ';');
                    collect_code_points_range(s.input, s.position, bad, |c: char| is_http_token_code_point(c));
                    let value = s.input.subrange(s.position, s.input.len() as int);
                    assert(value[bad - s.position] == s.input[bad]);
                    mime_parse_run_one_step(s);
                }

                $(
                    fn $case() {
                        hide(collect_http_quoted_string);
                        hide(mime_invalid_token);
                        hide(mime_parse_run);
                        let result = $input.parse::<mime::Mime>();
                        let ghost expected = $expected;
                        let ghost input = $input@;
                        // All test prefixes up to the offending byte are ASCII.
                        proof {
                            if let InvalidToken { pos, .. } = expected {
                                let i = pos as int;
                                assert(mime_invalid_token(input, i) == expected) by {
                                    reveal(mime_invalid_token);
                                    is_ascii_chars_encode_utf8(input.subrange(0, i));
                                    let c = input[i] as u32;
                                    if c == 0xE9 {
                                        assert(leading_byte_width_2(0xE9) == 0xC3) by (bit_vector);
                                    } else if c == 0x1F980 {
                                        assert(leading_byte_width_4(0x1F980) == 0xF0) by (bit_vector);
                                    } else {
                                        assert(leading_byte_width_1(c) == c as u8) by (bit_vector)
                                            requires c < 128;
                                    }
                                }
                            }
                        }
                        assert(mime_parse_final_state($input@).state == MimeParseState::Failure($expected)) by {
                            reveal(mime_parse_automaton::State::next);
                            reveal(mime_parse_automaton::State::next_by);
                            // Unfold through the first parameter's value check. The
                            // assertion still concerns the terminal result of the full run.
                            reveal_with_fuel(collect_code_points, 5);
                            let s = after_semicolon(input);
                            let s = mime_parse_run_one_step(s);
                            let (name, delimiter) = collect_code_points(
                                input, s.position, |c: char| c != ';' && c != '=',
                            );
                            if let InvalidToken { pos, .. } = expected {
                                // Give the name's token check a witness when the bad byte is in the name.
                                let i = pos as int - s.position;
                                if 0 <= i < name.len() {
                                    assert(name[i] == input[pos as int]);
                                }
                            }
                            let s = mime_parse_run_one_step(s);
                            let s = mime_parse_run_one_step(s);
                            let s = mime_parse_run_one_step(s);
                            let s = mime_parse_run_one_step(s);
                            if s.state == MimeParseState::ReadyToParseParameterValue {
                                assert(s.input == input);
                                assert(s.position == delimiter + 1);
                                if s.input[s.position] == ';' {
                                    let s = mime_parse_run_one_step(s);
                                    let s = mime_parse_run_one_step(s);
                                    mime_parse_run_one_step(s);
                                } else if let InvalidToken { pos, .. } = expected {
                                    invalid_unquoted_value(s, pos as int);
                                }
                            }
                        }
                        assert(match result {
                            Err(e) => error_view(&e) == expected,
                            Ok(_) => false,
                        });
                    }
                )+
            } => Ok(())
        }
    };
}

// Step 11.2: reject the first non-SPACE HTTP whitespace after a semicolon.
parameter_error_cases! {
    rejects_non_space_whitespace_after_semicolon,
    tab_after_semicolon: "text/html;\tfoo=bar" => InvalidToken { pos: 10, byte: b'\t' },
    tab_after_space: "text/html; \tfoo=bar" => InvalidToken { pos: 11, byte: b'\t' },
    lf_after_semicolon: "text/html;\nfoo=bar" => InvalidToken { pos: 10, byte: b'\n' },
    cr_after_semicolon: "text/html;\rfoo=bar" => InvalidToken { pos: 10, byte: b'\r' },
}

// Step 11.3: an empty name before a delimiter fails before any value is parsed.
parameter_error_cases! {
    rejects_empty_parameter_names,
    repeated_semicolon: "text/html;;" => InvalidToken { pos: 10, byte: b';' },
    empty_name: "text/html;=bar" => InvalidToken { pos: 10, byte: b'=' },
    empty_name_after_space: "text/html; =bar" => InvalidToken { pos: 11, byte: b'=' },
    empty_name_before_unterminated_quote: r#"text/html;="abc"# => InvalidToken { pos: 10, byte: b'=' },
}

// FIXME (fidelity, steps 11.2–11.5): only SPACE may precede a nonempty token name.
parameter_error_cases! {
    rejects_invalid_parameter_names,
    space_before_equal: "text/html;foo =bar" => InvalidToken { pos: 13, byte: b' ' },
}

// FIXME: (fidelity, 2026-10-13): Rust rejects these incomplete parameters.
// The automaton instead skips them and reaches Done (retaining bar=baz in the
// last case). These assertions deliberately remain required to verify successfully.
// Steps 11.5–11.6: EOF after a name and a misplaced ';' have distinct errors.
parameter_error_cases! {
    rejects_incomplete_parameters,
    no_equal: "text/html;foo" => MissingEqual,
    no_equal_before_semicolon: "text/html;foo;" => InvalidToken { pos: 13, byte: b';' },
    no_equal_before_next_parameter: "text/html;foo;bar=baz" => InvalidToken { pos: 13, byte: b';' },
}

// Step 11.9.3: here the name has an '=', but the value is empty before ';'.
parameter_error_cases! {
    rejects_empty_unquoted_value_before_semicolon,
    empty_before_final_semicolon: "text/html;foo=;" => InvalidToken { pos: 14, byte: b';' },
    empty_before_semicolon: "text/html;foo=;bar=baz" => InvalidToken { pos: 14, byte: b';' },
}

// FIXME (fidelity, step 11.9): unquoted values must be tokens. The first
// rejected byte of 'é' is 0xC3 in UTF-8, not the scalar value 0xE9.
parameter_error_cases! {
    rejects_invalid_unquoted_values,
    embedded_space: "text/html;foo=a b" => InvalidToken { pos: 15, byte: b' ' },
    slash: "text/html;foo=a/b" => InvalidToken { pos: 15, byte: b'/' },
    second_equal: "text/html;foo=a=b" => InvalidToken { pos: 15, byte: b'=' },
    trailing_space: "text/html;foo=bar " => InvalidToken { pos: 17, byte: b' ' },
    non_ascii: "text/html;foo=é" => InvalidToken { pos: 14, byte: 0xC3 },
    non_ascii_above_latin1: "text/html;foo=🦀" => InvalidToken { pos: 14, byte: 0xF0 },
}

// FIXME (fidelity): an invalid name takes precedence over MissingQuote.
parameter_error_cases! {
    rejects_invalid_name_before_unterminated_quote,
    space_before_equal: r#"text/html;foo ="abc"# => InvalidToken { pos: 13, byte: b' ' },
}

// FIXME: (proof): The parse precondition and Err assertion fail; the FromStr
// contract does not yet expose the quoted model's missing-quote outcome.
test_verify_one_file! {
    #[test] rejects_empty_quoted_value verus_code! {
        use vstd::prelude::*;

        fn test() {
            let result = r#"text/html;foo="""#.parse::<mime::Mime>();
            assert(result.is_err());
        }
    } => Ok(())
}

// FIXME: (proof): The parse precondition and Err assertion are unproved;
// the contract does not establish rejection of this unterminated value.
test_verify_one_file! {
    #[test] rejects_unterminated_quoted_value verus_code! {
        use vstd::prelude::*;

        fn test() {
            let result = r#"text/html;foo="ab"#.parse::<mime::Mime>();
            assert(result.is_err());
        }
    } => Ok(())
}

// FIXME: (proof): The parse precondition and Err assertion are unproved;
// the contract does not capture closing at this quote and rejecting trailing text.
test_verify_one_file! {
    #[test] rejects_backslash_quote_followed_by_text verus_code! {
        use vstd::prelude::*;

        fn test() {
            let result = r#"text/html;foo="a\"b""#.parse::<mime::Mime>();
            assert(result.is_err());
        }
    } => Ok(())
}

// FIXME: (proof): The parse precondition and Err assertion are unproved;
// the current result contract does not characterize post-quote validation.
test_verify_one_file! {
    #[test] rejects_junk_after_quoted_value verus_code! {
        use vstd::prelude::*;

        fn test() {
            let result = r#"text/html;foo="ab"C"#.parse::<mime::Mime>();
            assert(result.is_err());
        }
    } => Ok(())
}

const QUOTED_VALUE_ERROR: &str = verus_code! {
    use vstd::utf8::{is_ascii_chars, is_ascii_chars_encode_utf8, leading_byte_width_1};

    proof fn reject_quoted_control(s: mime_parse_automaton::State, bad: int)
        requires
            s.invariant(), s.state == MimeParseState::ReadyToParseParameterValue,
            s.position < bad < s.input.len(), s.input[s.position] == '"',
            forall|i: int| s.position < i < bad ==>
                is_rust_quoted_value_char(#[trigger] s.input[i]) && s.input[i] != '"',
            !is_rust_quoted_value_char(s.input[bad]), is_ascii_chars(s.input.subrange(0, bad)),
        ensures mime_parse_run(s).state == MimeParseState::Failure(
            MimeParseError::InvalidToken { pos: bad as nat, byte: s.input[bad] as u8 },
        ),
    {
        hide(mime_parse_run);
        hide(mime_invalid_token);
        reveal(mime_parse_automaton::State::next);
        reveal(mime_parse_automaton::State::next_by);
        quoted_prefix(s.input, s.position, bad);
        reveal_with_fuel(http_quoted_string_trace_from, 2);
        assert(collect_http_quoted_string(s.input, s.position, true)
            == Err(QuotedStringError::InvalidToken(bad)));
        mime_parse_run_one_step(s);
        // The entire prefix is ASCII, so the character and byte offsets coincide.
        reveal(mime_invalid_token);
        is_ascii_chars_encode_utf8(s.input.subrange(0, bad));
        let c = s.input[bad] as u32;
        assert(leading_byte_width_1(c) == c as u8) by (bit_vector) requires c < 128;
    }
};

// FIXME: (proof): The parse precondition and Err assertion are unproved;
// FromStr does not yet establish rejection of TAB in a quoted value.
// The proof now checks the InvalidToken payload at the TAB as well as rejection.
test_verify_one_file! {
    #[test] rejects_tab_in_quoted_value &format!("{QUOTED_PARAMETER_PROOFS}{QUOTED_VALUE_ERROR}{}", verus_code! {
        fn test() {
            proof {
                let s = html_parameters("text/html;foo=\"a\tb\""@);
                let s = before_quote(s, "foo"@);
                reject_quoted_control(s, 16);
            }
            let result = "text/html;foo=\"a\tb\"".parse::<mime::Mime>();
            assert(result.is_err());
            assert(match result {
                Err(e) => error_view(&e) == (MimeParseError::InvalidToken { pos: 16, byte: b'\t' }),
                Ok(_) => false,
            });
        }
    }) => Ok(())
}

// FIXME: (proof): The parse precondition and Err assertion are unproved;
// FromStr does not yet establish rejection of DEL in a quoted value.
// The proof now checks the InvalidToken payload at the DEL as well as rejection.
test_verify_one_file! {
    #[test] rejects_del_in_quoted_value &format!("{QUOTED_PARAMETER_PROOFS}{QUOTED_VALUE_ERROR}{}", verus_code! {
        fn test() {
            proof {
                let s = html_parameters("text/html;foo=\"a\u{007F}b\""@);
                let s = before_quote(s, "foo"@);
                reject_quoted_control(s, 16);
            }
            let result = "text/html;foo=\"a\u{007F}b\"".parse::<mime::Mime>();
            assert(result.is_err());
            assert(match result {
                Err(e) => error_view(&e) == (MimeParseError::InvalidToken { pos: 16, byte: 0x7F }),
                Ok(_) => false,
            });
        }
    }) => Ok(())
}
