//! wrela's syntax: the lexer (spec/lexical.md), the AST, the hand-written parser (held to
//! spec/grammar.ebnf by the oracle tests in `wrela-grammar`) and the formatter.

pub mod ast;
pub mod lexer;
pub mod parser;
pub mod token;

pub use lexer::{Lexed, lex};
pub use parser::{MAX_EXPR_DEPTH, MAX_NESTING, Parsed, parse, parse_code};
pub use token::{Comment, Token, TokenKind};
pub mod fmt;

#[cfg(test)]
mod pure_wrela_tests {
    use super::*;
    use ast::{FnKind, ItemKind};
    use wrela_diag::FileId;

    #[test]
    fn parses_and_formats_pure_wrela_fn_kinds_and_exact() {
        let src = "\
@exact
pub field fn sdf(x: f32) -> f32 {
    x
}

kernel flux fn shade_tile(x: f32) -> f32 {
    x
}

fiber fn patrol(ticks: u32) -> u32 {
    let field = ticks
    let kernel = field
    let fiber = kernel
    fiber
}
";
        let parsed = parse(FileId(0), src);
        assert!(
            !parsed.has_errors(),
            "unexpected parse errors: {:?}",
            parsed.diagnostics
        );
        assert_eq!(parsed.file.items.len(), 3);
        let kinds: Vec<FnKind> = parsed
            .file
            .items
            .iter()
            .map(|it| match &it.kind {
                ItemKind::Fn(f) => f.kind,
                other => panic!("expected Fn, got {other:?}"),
            })
            .collect();
        assert_eq!(kinds, vec![FnKind::Field, FnKind::KernelFlux, FnKind::Fiber]);
        let formatted = fmt::format(&parsed, src);
        assert!(formatted.contains("pub field fn sdf"));
        assert!(formatted.contains("kernel flux fn shade_tile"));
        assert!(formatted.contains("fiber fn patrol"));
    }
}
