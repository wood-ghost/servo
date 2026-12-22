/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. */

//! External MIME API regressions, with values observed in ordinary Rust.

#[macro_use]
#[allow(dead_code)] // The error-expectation helpers are exercised in mime_parse.rs.
mod common;

// Native-valued parsing from character sequences in spec mode. These check the
// existing contract; external-library correspondence remains a trusted boundary.

test_verify_one_file! {
    #[test] from_str_spec_matches_native_result verus_code! {
        use std::str::FromStr;
        use vstd::prelude::*;
        use crate::mime_api::{FromStrSpec, error_view, view};

        broadcast use crate::mime_api::lemma_spec_from_str_matches_result;

        fn test(input: String)
            requires <mime::Mime as FromStrSpec>::from_str_requires(input@),
        {
            let actual = mime::Mime::from_str(&input);
            let ghost modeled = mime::Mime::from_str_spec(input@);
            assert(match (actual, modeled) {
                (Ok(native), Ok(modeled_value)) => view(&native) == view(&modeled_value),
                (Err(native), Err(modeled_error)) => error_view(&native) == error_view(&modeled_error),
                _ => false,
            });
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] from_str_spec_equal_character_sequences verus_code! {
        use std::str::FromStr;
        use vstd::prelude::*;
        use crate::mime_api::{FromStrSpec, view};

        broadcast use crate::mime_api::lemma_spec_from_str_matches_result;

        fn test(input: String, same_text: String)
            requires
                input@ == same_text@,
                <mime::Mime as FromStrSpec>::from_str_requires(input@),
        {
            let actual = mime::Mime::from_str(&input);
            let ghost modeled = mime::Mime::from_str_spec(same_text@);
            assert(match (actual, modeled) {
                (Ok(native), Ok(modeled_value)) => view(&native) == view(&modeled_value),
                (Err(_), Err(_)) => true,
                _ => false,
            });
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] from_str_spec_css_without_exec_parse verus_code! {
        use vstd::prelude::*;
        use crate::mime_api::{FromStrSpec, essence_str};

        broadcast use {
            crate::mime_api::mime_parse_lemmas,
            crate::mime_api::lemma_spec_from_str_matches_result,
        };

        fn test() {
            let witness = mime::TEXT_CSS;
            assert(<mime::Mime as FromStrSpec>::from_str_ensures("text/css"@, Ok(witness)));
            let ghost parsed = mime::Mime::from_str_spec("text/css"@);
            assert(parsed is Ok);
            assert(essence_str(&parsed->Ok_0) == "text/css"@);
        }
    } => Ok(())
}

// Negative control: the original contract identifies parsed views, not opaque
// Mime values or error payloads. The spec parser must not strengthen that contract.
test_verify_one_file! {
    #[test] from_str_spec_does_not_assume_raw_equality verus_code! {
        use std::str::FromStr;
        use vstd::prelude::*;
        use crate::mime_api::{FromStrSpec, view};

        broadcast use crate::mime_api::lemma_spec_from_str_matches_result;

        fn test(input: String)
            requires <mime::Mime as FromStrSpec>::from_str_requires(input@),
        {
            let actual = mime::Mime::from_str(&input);
            let ghost modeled = mime::Mime::from_str_spec(input@);
            assert(match (actual, modeled) {
                (Ok(native), Ok(modeled_value)) => view(&native) == view(&modeled_value),
                (Err(_), Err(_)) => true,
                _ => false,
            });
            assert(actual == modeled); // FAILS
        }
    } => Err(err) => common::assert_one_fails(err)
}

// Accessors and cloning. Constants isolate these cases from parsing requirements.

test_verify_one_file! {
    #[test] mime_constant_components verus_code! {
        use vstd::prelude::*;

        #[verifier::auto_reveal_strlit]
        fn test() {
            let mime = mime::TEXT_PLAIN_UTF_8;
            let type_ = mime.type_().as_str();
            let subtype = mime.subtype().as_str();
            let suffix = mime.suffix();
            let essence = mime.essence_str();
            assert(type_@ == "text"@);
            assert(subtype@ == "plain"@);
            assert(suffix.is_none());
            assert(essence@ =~= "text/plain"@);
            let ghost view = crate::mime_api::view(&mime);
            assert(view.params =~= seq![("charset"@, "utf-8"@)]);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] mime_constant_suffix verus_code! {
        use vstd::prelude::*;

        fn test() {
            let mime = mime::IMAGE_SVG;
            let type_ = mime.type_().as_str();
            let subtype = mime.subtype().as_str();
            let suffix = mime.suffix().unwrap().as_str();
            let essence = mime.essence_str();
            assert(type_@ == "image"@);
            assert(subtype@ == "svg"@);
            assert(suffix@ == "xml"@);
            assert(essence@ == "image/svg+xml"@);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] mime_clone_constant_components verus_code! {
        use vstd::prelude::*;

        #[verifier::auto_reveal_strlit]
        fn test() {
            let original = mime::TEXT_PLAIN_UTF_8;
            let cloned = original.clone();
            let type_ = cloned.type_().as_str();
            let subtype = cloned.subtype().as_str();
            let suffix = cloned.suffix();
            let essence = cloned.essence_str();
            assert(type_@ == "text"@);
            assert(subtype@ == "plain"@);
            assert(suffix.is_none());
            assert(essence@ =~= "text/plain"@);
            let ghost view = crate::mime_api::view(&cloned);
            assert(view.params =~= seq![("charset"@, "utf-8"@)]);
        }
    } => Ok(())
}

// Equality: bind the executable comparison result, then check the Rust oracle.

test_verify_one_file! {
    #[test] mime_eq_constants verus_code! {
        use vstd::prelude::*;

        fn test() {
            let plain = mime::TEXT_PLAIN;
            let other_plain = mime::TEXT_PLAIN;
            let html = mime::TEXT_HTML;
            let same = plain == other_plain;
            let different = plain == html;
            assert(same);
            assert(!different);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] name_as_str verus_code! {
        use vstd::prelude::*;

        fn test() {
            let name = mime::TEXT;
            let text = name.as_str();
            assert(text@ == "text"@);
        }
    } => Ok(())
}
