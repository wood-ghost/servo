/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. */

//! Domain checks for the production matcher preconditions. The corresponding
//! native MP4 cases in tests/mime_classifier.rs execute the upstream matcher.

#[macro_use]
mod common;

const REQUIREMENTS: &str = concat!(
    "#[path = \"",
    env!("CARGO_MANIFEST_DIR"),
    "/mime_classifier_specs/requires/mp4.rs\"]\nmod mp4_requires;\n",
);

test_verify_one_file! {
    #[test] mp4_requires_excludes_small_boxes &format!("{REQUIREMENTS}{}", verus_code! {
        use vstd::prelude::*;
        use crate::mp4_requires::mp4_matches_requires;

        proof fn test(size: u8)
            requires size == 0 || size == 4 || size == 8 || size == 12,
        {
            let data = seq![0u8, 0, 0, size, b'f', b't', b'y', b'p', b'i', b's', b'o', b'm'];
            assert(!mp4_matches_requires(data));
        }
    }) => Ok(())
}

test_verify_one_file! {
    #[test] mp4_requires_allows_early_exits &format!("{REQUIREMENTS}{}", verus_code! {
        use vstd::prelude::*;
        use crate::mp4_requires::mp4_matches_requires;

        #[verifier::auto_reveal_byteslit]
        proof fn test() {
            assert(mp4_matches_requires(b""@));
            assert(mp4_matches_requires(b"\x00\x00\x00\x0cftypiso"@));
            assert(mp4_matches_requires(b"\x00\x00\x00\x05ftypisom"@));
            assert(mp4_matches_requires(b"\x00\x00\x00\x14ftypisom"@));
            assert(mp4_matches_requires(b"\x00\x00\x00\x0cfreeisom"@));
            assert(mp4_matches_requires(b"\x00\x00\x00\x0cftypmp41"@));
        }
    }) => Ok(())
}

test_verify_one_file! {
    #[test] mp4_requires_allows_valid_ranges &format!("{REQUIREMENTS}{}", verus_code! {
        use vstd::prelude::*;
        use crate::mp4_requires::mp4_matches_requires;

        #[verifier::auto_reveal_byteslit]
        proof fn test() {
            assert(mp4_matches_requires(b"\x00\x00\x00\x10ftypisom\x00\x00\x00\x00"@));
            assert(mp4_matches_requires(b"\x00\x00\x00\x14ftypisom\x00\x00\x00\x00mp41"@));
        }
    }) => Ok(())
}

test_verify_one_file! {
    #[test] mp4_requires_rejects_invalid_claim &format!("{REQUIREMENTS}{}", verus_code! {
        use vstd::prelude::*;
        use crate::mp4_requires::mp4_matches_requires;

        #[verifier::auto_reveal_byteslit]
        proof fn test() {
            assert(mp4_matches_requires(b"\x00\x00\x00\x0cftypisom"@)); // FAILS
        }
    }) => Err(err) => common::assert_one_fails(err)
}

// Give the production classifier modules their usual imports in the standalone
// test crate. Only the LoadContext enum comes from outside those modules.
const NET: &str = env!("CARGO_MANIFEST_DIR");

test_verify_one_file! {
    #[test] bmp_pattern_length_boundaries &format!(r#"
        #[path = "{NET}/mime_classifier.rs"] mod mime_classifier;
        #[path = "{NET}/mime_classifier_specs/mod.rs"] mod mime_classifier_specs;
        #[path = "{NET}/verus_specs/external/std/mod.rs"] mod std_specs;
        {}
    "#, verus_code! {
        mod verus_specs {
            pub mod external {
                pub(crate) use crate::{mime_api as mime, std_specs as std};
            }
        }

        pub enum LoadContext {
            Browsing, Image, AudioVideo, Plugin, Style, Script, Font, TextTrack, CacheManifest,
        }

        use vstd::prelude::*;
        use crate::mime_api::{image_bmp_identity, option_view};
        use crate::mime_classifier::{ByteMatcher, MIMEChecker, MimeClassifier};
        use crate::mime_classifier_specs::byte_matcher::{
            lemma_byte_matcher_valid, pattern_matching_at, pattern_matching_success,
        };
        use crate::mime_classifier_specs::classifier::{MIMECheckerSpec, image_type_pattern_matching_algo};
        use crate::mime_classifier_specs::is_image_bmp;

        #[verifier::auto_reveal_byteslit]
        fn test(classifier: &MimeClassifier) {
            broadcast use lemma_byte_matcher_valid;
            let bmp = ByteMatcher {
                pattern: b"BM",
                mask: b"\xFF\xFF",
                leading_ignore: &[],
                content_type: mime::IMAGE_BMP,
            };
            assert(is_image_bmp(&bmp));
            assert(bmp.validate_spec());
            let ghost ignored = Set::<u8>::empty();
            assert(ext_equal(bmp.leading_ignore@.to_set(), ignored));
            assert(pattern_matching_at(b"BM"@, bmp.pattern@, bmp.mask@, ignored, 0));
            assert(!pattern_matching_success(b"B"@, bmp.pattern@, bmp.mask@, ignored));
            assert(pattern_matching_at(b"BMx"@, bmp.pattern@, bmp.mask@, ignored, 0));

            let exact = bmp.classify(b"BM");
            let short = bmp.classify(b"B");
            let longer = bmp.classify(b"BMx");
            let ghost expected = Some(image_bmp_identity());
            assert(option_view(&exact) == expected);
            assert(short == None);
            assert(option_view(&longer) == expected);

            assert(image_type_pattern_matching_algo(classifier, b"BM"@) == expected);
            assert(image_type_pattern_matching_algo(classifier, b"B"@) == None);
            assert(image_type_pattern_matching_algo(classifier, b"BMx"@) == expected);

            // Validation alone cannot justify Servo's equality shortcut.
            let skips_b = ByteMatcher { leading_ignore: b"B", ..bmp };
            assert(skips_b.validate_spec());
            assert(!skips_b.classify_requires(b"BM"@));
            assert(skips_b.classify_requires(b"BMx"@));
        }
    }) => Ok(())
}
