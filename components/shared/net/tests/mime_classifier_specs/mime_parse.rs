/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. */

//! Verification regressions for the external MIME parsing contract.
//! Expected values were checked by ordinary Rust execution of mime 0.3.17.
//! The MIME cases require verified success, including proof of Err for rejected input.
//! Bind executable accessor results before using them in proof-mode assertions.
//! Compare string contents through their views, not logical reference equality.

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

// Pure-model cases for suffix splitting, independent of the parent parser.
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
            assert(s.type_ =~= seq!['t', 'e', 'x', 't']);
            assert(s.position == 4);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            assert(s.subtype =~= seq!['h', 't', 'm', 'l']);
            assert(s.position == 9);
            let s = mime_parse_run_one_step(s);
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
// and Rust mime 0.3.17. This isolates suffix splitting and normalization from parameters.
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
        use crate::mime_api::{
            mime_parse_automaton, MimeParseState, collect_code_points, mime_parse_final_state,
            mime_parse_initialize_properties, mime_parse_run, mime_parse_run_one_step,
        };

        proof fn check_failure(input: Seq<char>)
            requires input == seq![] || input == seq!['t', 'e', 'x', 't']
                || input == seq!['/', 'h', 't', 'm', 'l'],
            ensures mime_parse_final_state(input).state == MimeParseState::Failure,
        {
            hide(mime_parse_run);
            reveal_with_fuel(collect_code_points, 12);
            reveal(mime_parse_automaton::State::next);
            reveal(mime_parse_automaton::State::next_by);
            let initial = mime_parse_automaton::take_step::initialize(input);
            mime_parse_initialize_properties(input, initial);
            let s = mime_parse_run_one_step(initial);
            let result = mime_parse_run_one_step(s);
            assert(result.state == MimeParseState::Failure);
        }

        proof fn test() {
            check_failure(seq![]);
            check_failure(seq!['t', 'e', 'x', 't']);
            check_failure(seq!['/', 'h', 't', 'm', 'l']);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] model_mime_parse_final_state_parameters verus_code! {
        use vstd::prelude::*;
        use crate::mime_api::{
            mime_parse_automaton, MimeParseState, ascii_lowercase, collect_code_points,
            scan_end, mime_parse_final_state,
            mime_parse_initialize_properties, mime_parse_run, mime_parse_run_one_step,
        };

        spec fn sample_input() -> Seq<char> {
            seq!['t', '/', 's', ';', 'a', '=', 'b', ';', 'c', '=', 'd']
        }

        proof fn test() {
            hide(mime_parse_run);
            hide(collect_code_points);
            reveal_with_fuel(scan_end, 3);
            reveal(crate::mime_api::parameters::read_parameter);
            reveal(mime_parse_automaton::State::next);
            reveal(mime_parse_automaton::State::next_by);
            assert(collect_code_points(sample_input(), 0, |c: char| c != '/')
                =~~= (seq!['t'], 1int)) by (compute_only);
            assert(collect_code_points(sample_input(), 2, |c: char| c != ';')
                =~~= (seq!['s'], 3int)) by (compute_only);
            assert(ascii_lowercase(seq!['t']) =~= seq!['t']) by (compute);
            assert(ascii_lowercase(seq!['s']) =~= seq!['s']) by (compute);
            assert(ascii_lowercase(seq!['a']) =~= seq!['a']) by (compute);
            assert(ascii_lowercase(seq!['c']) =~= seq!['c']) by (compute);
            let input = sample_input();
            let initial = mime_parse_automaton::take_step::initialize(input);
            mime_parse_initialize_properties(input, initial);
            let s = mime_parse_run_one_step(initial);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            assert(s.state == MimeParseState::SubtypeCollected);
            assert(s.position == 3);
            assert(s.subtype =~= seq!['s']);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            let s = mime_parse_run_one_step(s);
            assert(s.state == MimeParseState::LoopHead);
            assert(s.position == 3);
            let s = mime_parse_run_one_step(s);
            assert(s.state == MimeParseState::LoopHead);
            assert(s.position == 7);
            assert(s.parameters =~~= seq![(seq!['a'], seq!['b'])]);
            let result = mime_parse_run_one_step(s);
            assert(result.state == MimeParseState::Done);
            assert(result.position == input.len());
            assert(result.type_ =~= seq!['t']);
            assert(result.subtype =~= seq!['s']);
            assert(result.parameters =~~= seq![(seq!['a'], seq!['b']), (seq!['c'], seq!['d'])]);
            assert(mime_parse_final_state(input) == result);
        }
    } => Ok(())
}

// Share only proved scanner/range rules and unfolding hints across these
// clients. Fuel is for these concrete parameter lists, not a parser input bound.
macro_rules! parser_client {
    (use vstd::prelude::*; $(fn $case:ident() { $($body:tt)* })+) => {
        verus_code! {
            use vstd::prelude::*;
            broadcast use {
                crate::mime_api::mime_evaluation_lemmas,
                crate::mime_api::lemma_mime_parse_lowercase_str,
                crate::mime_api::lemma_mime_parse_suffix_index,
                crate::mime_api::mime_essence_str_lemmas,
            };
            $(fn $case() {
                hide(crate::mime_api::collect_code_points);
                hide(crate::mime_api::scan_end);
                reveal(crate::mime_api::parameters::read_parameter);
                reveal_with_fuel(crate::mime_api::parameters::read_parameters, 4);
                $($body)*
            })+
        }
    };
}

test_verify_one_file! {
    #[test] parse_plain_mime parser_client! {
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

// Name, charset value, type and full subtype all undergo ASCII normalization.
test_verify_one_file! {
    #[test] parse_normalized_suffix_and_charset verus_code! {
        use vstd::prelude::*;
        use crate::mime_api::{ascii_lowercase, lemma_mime_head_at, parameters::*};

        proof fn charset(input: Seq<char>)
            requires input == "IMAGE/SVG+XML;CHARSET=UTF-8"@,
            ensures read_parameters(input, 13, seq![], None) == Some(seq![("charset"@, "utf-8"@)]),
        {
            reveal_with_fuel(read_parameters, 2);
            lemma_unquoted_parameter_at(input, 13, 14, 21, 27);
            assert(ascii_lowercase(input.subrange(14, 21)) =~= "charset"@);
            assert(ascii_lowercase(input.subrange(22, 27)) =~= "utf-8"@);
        }

        fn test() {
            proof {
                let input = "IMAGE/SVG+XML;CHARSET=UTF-8"@;
                charset(input);
                lemma_mime_head_at(input, 5, 13, seq![("charset"@, "utf-8"@)]);
                assert(ascii_lowercase(input.subrange(0, 5)) =~= "image"@);
                assert(ascii_lowercase(input.subrange(6, 13)) =~= "svg+xml"@);
                assert("svg+xml"@[3] == '+');
                "svg+xml"@.index_of_last_ensures('+');
            }
            let mime = "IMAGE/SVG+XML;CHARSET=UTF-8".parse::<mime::Mime>().unwrap();
            let type_ = mime.type_().as_str();
            let subtype = mime.subtype().as_str();
            let suffix = mime.suffix().unwrap().as_str();
            let essence = mime.essence_str();
            assert(type_@ == "image"@);
            assert(subtype@ =~= "svg"@);
            assert(suffix@ =~= "xml"@);
            assert(essence@ =~= "image/svg+xml"@);
            let ghost mime_view = crate::mime_api::view(&mime);
            assert(mime_view.params =~~= seq![("charset"@, "utf-8"@)]);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] parse_type_and_subtype_in_ascii_lowercase parser_client! {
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

test_verify_one_file! {
    #[test] parse_structured_suffix parser_client! {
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

test_verify_one_file! {
    #[test] parse_parameter_names_in_lowercase_preserving_other_values verus_code! {
        use vstd::prelude::*;
        use crate::mime_api::{ascii_lowercase, lemma_mime_head_at, parameters::*};

        proof fn parameters(input: Seq<char>)
            requires input == "multipart/form-data;BOUNDARY=AbC123;Foo=MiXeD"@,
            ensures read_parameters(input, 19, seq![], None) ==
                Some(seq![("boundary"@, "AbC123"@), ("foo"@, "MiXeD"@)]),
        {
            reveal_with_fuel(read_parameters, 3);
            lemma_unquoted_parameter_at(input, 19, 20, 28, 35);
            lemma_unquoted_parameter_at(input, 35, 36, 39, 45);
            assert(ascii_lowercase(input.subrange(20, 28)) =~= "boundary"@);
            assert(input.subrange(29, 35) =~= "AbC123"@);
            assert(ascii_lowercase(input.subrange(36, 39)) =~= "foo"@);
            assert(input.subrange(40, 45) =~= "MiXeD"@);
        }

        fn test() {
            proof {
                let input = "multipart/form-data;BOUNDARY=AbC123;Foo=MiXeD"@;
                parameters(input);
                lemma_mime_head_at(input, 9, 19, seq![("boundary"@, "AbC123"@), ("foo"@, "MiXeD"@)]);
                assert(ascii_lowercase(input.subrange(0, 9)) =~= "multipart"@);
                assert(ascii_lowercase(input.subrange(10, 19)) =~= "form-data"@);
                "form-data"@.index_of_last_ensures('+');
            }
            let mime = "multipart/form-data;BOUNDARY=AbC123;Foo=MiXeD".parse::<mime::Mime>().unwrap();
            let type_ = mime.type_().as_str();
            let subtype = mime.subtype().as_str();
            let suffix = mime.suffix();
            let essence = mime.essence_str();
            assert(type_@ == "multipart"@);
            assert(subtype@ == "form-data"@);
            assert(suffix.is_none());
            assert(essence@ =~= "multipart/form-data"@);
            let ghost mime_view = crate::mime_api::view(&mime);
            assert(mime_view.params =~~= seq![("boundary"@, "AbC123"@), ("foo"@, "MiXeD"@)]);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] parse_multiple_unquoted_parameters parser_client! {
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
            assert(mime_view.params =~~= seq![("foo"@, "ab"@), ("bar"@, "cd"@)]);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] parse_quoted_parameter parser_client! {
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
            assert(mime_view.params =~~= seq![("foo"@, "ab"@)]);
        }
    } => Ok(())
}

// The first quote after the opening quote counts as data in mime 0.3.17.
test_verify_one_file! {
    #[test] parse_triple_quote_as_one_quote parser_client! {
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
            assert(mime_view.params =~~= seq![("foo"@, "\""@)]);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] parse_backslash_as_ordinary_quoted_data parser_client! {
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
            assert(mime_view.params =~~= seq![("foo"@, r"a\b"@)]);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] parse_quoted_semicolon_and_following_parameter parser_client! {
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
            assert(mime_view.params =~~= seq![("foo"@, "a;b"@), ("bar"@, "c"@)]);
        }
    } => Ok(())
}

// Both multibyte scalars are accepted as quoted data, including the non-BMP one.
test_verify_one_file! {
    #[test] parse_unicode_quoted_value parser_client! {
        use vstd::prelude::*;

        fn test() {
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
            assert(mime_view.params =~~= seq![("foo"@, "é🦀"@)]);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] parse_parameter_after_unicode_value parser_client! {
        use vstd::prelude::*;

        fn test() {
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
            assert(mime_view.params =~~= seq![("pre"@, "é"@), ("foo"@, "ab"@)]);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] parse_duplicate_parameter_lookup parser_client! {
        use vstd::prelude::*;

        fn test() {
            let ghost scanned = crate::mime_api::evaluate_mime("text/html;foo=first;FOO=second"@);
            assert(scanned.is_some());
            assert(scanned.unwrap().params =~~= seq![("foo"@, "first"@), ("foo"@, "second"@)]);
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
            proof { crate::mime_api::lemma_parameter_texts(&mime); }
            let lookup = mime.get_param("foo");
            let ghost entries = crate::mime_api::parameter_entries(&mime);
            assert(crate::mime_api::name_identity(&entries[0].0) == "foo"@);
            assert(crate::mime_api::parameter_name_matches("foo"@, "foo"@));
            assert(lookup == Some(entries[0].1));
            let first = lookup.unwrap().as_str();
            assert(first@ == "first"@);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] parse_empty_unquoted_value_at_end parser_client! {
        use vstd::prelude::*;

        fn test() {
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
            assert(mime_view.params =~~= seq![("foo"@, ""@)]);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] parse_leading_plus_without_suffix parser_client! {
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

test_verify_one_file! {
    #[test] parse_suffix_after_last_plus parser_client! {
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

test_verify_one_file! {
    #[test] rejects_missing_or_invalid_type parser_client! {
        use vstd::prelude::*;

        fn test() {
            let empty = "".parse::<mime::Mime>();
            assert(empty.is_err());
        }
        fn missing_slash() {
            let no_slash = "text".parse::<mime::Mime>();
            assert(no_slash.is_err());
        }
        fn missing_type() {
            let no_type = "/html".parse::<mime::Mime>();
            assert(no_type.is_err());
        }
        fn invalid_type() {
            let invalid_token = "te xt/html".parse::<mime::Mime>();
            let ghost ty = crate::mime_api::collect_code_points("te xt/html"@, 0, |c: char| c != '/').0;
            assert(ty[2] == ' ');
            assert(!crate::mime_api::is_http_token_code_point(ty[2]));
            assert(invalid_token.is_err());
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] rejects_incomplete_parameters parser_client! {
        use vstd::prelude::*;

        fn test() {
            let no_equal = "text/html;foo".parse::<mime::Mime>();
            assert(no_equal.is_err());
        }
        fn terminated_name() {
            let no_equal_before_semicolon = "text/html;foo;".parse::<mime::Mime>();
            assert(no_equal_before_semicolon.is_err());
        }
        fn empty_before_separator() {
            let empty_before_semicolon = "text/html;foo=;bar=baz".parse::<mime::Mime>();
            assert(empty_before_semicolon.is_err());
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] rejects_empty_quoted_value parser_client! {
        use vstd::prelude::*;

        fn test() {
            let result = r#"text/html;foo="""#.parse::<mime::Mime>();
            assert(result.is_err());
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] rejects_unterminated_quoted_value parser_client! {
        use vstd::prelude::*;

        fn test() {
            let result = r#"text/html;foo="ab"#.parse::<mime::Mime>();
            assert(result.is_err());
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] rejects_backslash_quote_followed_by_text parser_client! {
        use vstd::prelude::*;

        fn test() {
            let result = r#"text/html;foo="a\"b""#.parse::<mime::Mime>();
            assert(result.is_err());
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] rejects_junk_after_quoted_value parser_client! {
        use vstd::prelude::*;

        fn test() {
            let result = r#"text/html;foo="ab"C"#.parse::<mime::Mime>();
            assert(result.is_err());
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] rejects_tab_in_quoted_value parser_client! {
        use vstd::prelude::*;

        fn test() {
            let result = "text/html;foo=\"a\tb\"".parse::<mime::Mime>();
            assert(result.is_err());
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] rejects_del_in_quoted_value parser_client! {
        use vstd::prelude::*;

        fn test() {
            let result = "text/html;foo=\"a\u{007F}b\"".parse::<mime::Mime>();
            assert(result.is_err());
        }
    } => Ok(())
}

// mime only skips SPACE after a semicolon or a closing quote. An empty
// subtype is accepted at EOF, but cannot introduce parameters.
test_verify_one_file! {
    #[test] rust_delimiter_boundaries parser_client! {
        use vstd::prelude::*;

        fn empty_subtype() {
            let m = "t/".parse::<mime::Mime>().unwrap();
            let subtype = m.subtype().as_str();
            assert(subtype@ =~= ""@);
        }
        fn empty_before_parameters() {
            let r = "t/;x=y".parse::<mime::Mime>();
            assert(r.is_err());
        }
        fn empty_list() {
            let m = "t/s;  ".parse::<mime::Mime>().unwrap();
            assert(crate::mime_api::view(&m).params.len() == 0);
        }
        fn tab_before_name() {
            let r = "t/s;\tx=y".parse::<mime::Mime>();
            assert(r.is_err());
        }
        fn empty_name() {
            let r = "t/s;=x".parse::<mime::Mime>();
            assert(r.is_err());
        }
        fn repeated_separator() {
            let r = "t/s;;".parse::<mime::Mime>();
            assert(r.is_err());
        }
        fn no_trailing_trim() {
            let r = "t/s;x=y ".parse::<mime::Mime>();
            assert(r.is_err());
        }
        fn no_leading_trim() {
            let r = " t/s".parse::<mime::Mime>();
            let ghost ty = crate::mime_api::collect_code_points(" t/s"@, 0, |c: char| c != '/').0;
            assert(ty[0] == ' ' && !crate::mime_api::is_http_token_code_point(ty[0]));
            assert(r.is_err());
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] rust_compact_charset parser_client! {
        use vstd::prelude::*;

        fn compact() {
            let m = "t/s; charset=\"UTF-8\"".parse::<mime::Mime>().unwrap();
            assert(crate::mime_api::view(&m).params =~~= seq![("charset"@, "utf-8"@)]);
        }
        fn promoted() {
            let m = "t/s; charset=\"UTF-8\";a=b".parse::<mime::Mime>().unwrap();
            assert(crate::mime_api::view(&m).params =~~= seq![("charset"@, "\"utf-"@), ("a"@, "b"@)]);
        }
        fn custom_from_start() {
            let m = "t/s;charset=\"UTF-8\";a=b".parse::<mime::Mime>().unwrap();
            assert(crate::mime_api::view(&m).params =~~= seq![("charset"@, "utf-8"@), ("a"@, "b"@)]);
        }
    } => Ok(())
}

// Independent observations from the pinned Rust implementation, including its
// fixed-offset reconstruction of a compact charset when a second entry arrives.
#[test]
fn pinned_parser_boundaries() {
    for (input, essence, params) in [
        ("t/", "t/", vec![]),
        ("t/s;  ", "t/s", vec![]),
        ("t/s;a=", "t/s", vec![("a", "")]),
        ("t/s;A=one;a=two", "t/s", vec![("a", "one"), ("a", "two")]),
        ("t/s;a=\"é🦀\" ; b=Z", "t/s", vec![("a", "é🦀"), ("b", "Z")]),
        ("t/s; charset=\"UTF-8\"", "t/s", vec![("charset", "utf-8")]),
        (
            "t/s; charset=\"UTF-8\";a=b",
            "t/s",
            vec![("charset", "\"utf-"), ("a", "b")],
        ),
        (
            "t/s;charset=\"UTF-8\";a=b",
            "t/s",
            vec![("charset", "utf-8"), ("a", "b")],
        ),
    ] {
        let m = input.parse::<mime::Mime>().unwrap();
        assert_eq!(m.essence_str(), essence, "{input:?}");
        assert_eq!(
            m.params()
                .map(|(n, v)| (n.as_str(), v.as_str()))
                .collect::<Vec<_>>(),
            params,
            "{input:?}"
        );
        for (name, _) in &params {
            let first = params.iter().find(|(key, _)| key == name).unwrap().1;
            assert_eq!(m.get_param(*name).unwrap().as_str(), first, "{input:?}");
        }
    }
    for input in [
        " t/s",
        "t/s ",
        "t/;x=y",
        "t/s;\tx=y",
        "t/s;;",
        "t/s;=x",
        "t/s;a=b ",
        "t/s;a=;b=c",
    ] {
        assert!(input.parse::<mime::Mime>().is_err(), "{input:?}");
    }
}
