//! One iteration of `mime 0.3.17`'s `params_from_str`, starting at `;`.
//! The next cursor is either another semicolon or EOF. Positions count scalars:
//! token and delimiter bytes are ASCII, and quoted content is sliced from the input.
use super::http_quoted_string::{
    collect_http_quoted_string, collect_http_quoted_string_properties,
};
use super::utils::{
    ascii_lowercase, is_http_token_code_point, scan_end, scan_end_at, scan_end_bounds,
};
use vstd::prelude::*;

verus! {

pub type Parameters = Seq<(Seq<char>, Seq<char>)>;

pub ghost struct Parameter {
    pub name: Seq<char>,
    pub value: Seq<char>,
    pub next: int,
    // When ParamSource::Utf8 is promoted to Custom, the crate reconstructs
    // the first value's indices from the name, even when it was quoted.
    // https://docs.rs/mime/0.3.17/src/mime/parse.rs.html#280-300
    pub on_promotion: Option<Seq<char>>,
}

pub ghost enum ParameterRead {
    End,
    Invalid,
    Entry(Parameter),
}

pub open spec fn read_value(input: Seq<char>, start: int) -> Option<(Seq<char>, int)>
    recommends
        0 <= start <= input.len(),
{
    if start < input.len() && input[start] == '"' {
        match collect_http_quoted_string(input, start, true) {
            Err(_) => None,
            Ok((value, after_quote)) => Some(
                (value, scan_end(input, after_quote, |c: char| c == ' ')),
            ),
        }
    } else {
        let end = scan_end(input, start, |c: char| is_http_token_code_point(c));
        if end == start && end < input.len() {
            None
        } else {
            Some((input.subrange(start, end), end))
        }
    }
}

#[verifier::auto_reveal_strlit]
#[verifier::opaque]
pub open spec fn read_parameter(input: Seq<char>, semi: int) -> ParameterRead {
    let start = scan_end(input, semi + 1, |c: char| c == ' ');
    let equal = scan_end(input, start, |c: char| is_http_token_code_point(c));
    if semi < 0 || semi >= input.len() || input[semi] != ';' {
        ParameterRead::Invalid
    } else if start == input.len() {
        ParameterRead::End
    } else if equal == start || equal >= input.len() || input[equal] != '=' {
        ParameterRead::Invalid
    } else {
        let name = ascii_lowercase(input.subrange(start, equal));
        let value_start = equal + 1;
        match read_value(input, value_start) {
            Some((raw, next)) if next == input.len() || input[next] == ';' => {
                let value = if name == "charset"@ {
                    ascii_lowercase(raw)
                } else {
                    raw
                };
                let on_promotion = if start == semi + 2 && name == "charset"@ && value == "utf-8"@
                    && value_start < input.len() && input[value_start] == '"' {
                    Some(ascii_lowercase(input.subrange(value_start, value_start + 5)))
                } else {
                    None
                };
                ParameterRead::Entry(Parameter { name, value, next, on_promotion })
            },
            _ => ParameterRead::Invalid,
        }
    }
}

pub proof fn read_parameter_progress(input: Seq<char>, semi: int)
    requires
        0 <= semi <= input.len(),
    ensures
        match read_parameter(input, semi) {
            ParameterRead::Entry(p) => semi < p.next <= input.len() && (p.next < input.len()
                ==> input[p.next] == ';'),
            _ => true,
        },
{
    reveal(read_parameter);
    if semi < input.len() && input[semi] == ';' {
        scan_end_bounds(input, semi + 1, |c: char| c == ' ');
        let start = scan_end(input, semi + 1, |c: char| c == ' ');
        scan_end_bounds(input, start, |c: char| is_http_token_code_point(c));
        let value_start = scan_end(input, start, |c: char| is_http_token_code_point(c)) + 1;
        if value_start <= input.len() {
            if value_start < input.len() && input[value_start] == '"' {
                collect_http_quoted_string_properties(input, value_start, true);
                if let Ok((_, end)) = collect_http_quoted_string(input, value_start, true) {
                    scan_end_bounds(input, end, |c: char| c == ' ');
                }
            } else {
                scan_end_bounds(input, value_start, |c: char| is_http_token_code_point(c));
            }
        }
    }
}

pub open spec fn append_parameter(
    params: Parameters,
    promotion: Option<Seq<char>>,
    p: Parameter,
) -> Parameters {
    let prev = match promotion {
        Some(v) if params.len() == 1 => params.update(0, (params[0].0, v)),
        _ => params,
    };
    prev.push((p.name, p.value))
}

/// Verify an unquoted parameter from its lexical spans. Useful when checking
/// a concrete input: clients supply offsets, never an assumed parsing result.
#[verifier::auto_reveal_strlit]
pub proof fn lemma_unquoted_parameter_at(
    input: Seq<char>,
    semi: int,
    name: int,
    equal: int,
    end: int,
)
    requires
        0 <= semi < name < equal < end <= input.len(),
        input[semi] == ';',
        input[equal] == '=',
        end < input.len() ==> end > equal + 1 && input[end] == ';',
        forall|i: int| semi < i < name ==> #[trigger] input[i] == ' ',
        forall|i: int|
            name <= i < equal || equal < i < end ==> is_http_token_code_point(#[trigger] input[i]),
    ensures
        ({
            let key = ascii_lowercase(input.subrange(name, equal));
            let raw = input.subrange(equal + 1, end);
            read_parameter(input, semi) == ParameterRead::Entry(
                Parameter {
                    name: key,
                    value: if key == "charset"@ {
                        ascii_lowercase(raw)
                    } else {
                        raw
                    },
                    next: end,
                    on_promotion: None,
                },
            )
        }),
{
    reveal(read_parameter);
    scan_end_at(input, semi + 1, name, |c: char| c == ' ');
    scan_end_at(input, name, equal, |c: char| is_http_token_code_point(c));
    scan_end_at(input, equal + 1, end, |c: char| is_http_token_code_point(c));
}

/// Fold the same parameter transitions that the parent automaton takes. The
/// progress lemma discharges the decrease for every successful read.
pub open spec fn read_parameters(
    input: Seq<char>,
    pos: int,
    params: Parameters,
    promotion: Option<Seq<char>>,
) -> Option<Parameters>
    decreases input.len() - pos,
{
    decreases_by(read_parameters_decreases);
    if pos == input.len() {
        Some(params)
    } else if pos < 0 || pos > input.len() {
        None
    } else {
        match read_parameter(input, pos) {
            ParameterRead::End => Some(params),
            ParameterRead::Invalid => None,
            ParameterRead::Entry(p) => read_parameters(
                input,
                p.next,
                append_parameter(params, promotion, p),
                if params.len() == 0 {
                    p.on_promotion
                } else {
                    None
                },
            ),
        }
    }
}

#[verifier::decreases_by]
proof fn read_parameters_decreases(
    input: Seq<char>,
    pos: int,
    params: Parameters,
    promotion: Option<Seq<char>>,
) {
    if 0 <= pos < input.len() {
        read_parameter_progress(input, pos);
    }
}

} // verus!
