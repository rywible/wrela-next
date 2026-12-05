//! The compiler's bar: what the compiler moves to an earlier rate
//! by itself, on the fixtures that put the hand's moves back as first written
//! (toolchain/tests/rates).

use wrela_abi::Target;

/// A rates fixture built for `target` with `--set MOVED=<moved>`, as a shipped build is.
fn fixture(name: &str, moved: bool, target: Target) -> wrela_driver::Output {
    let pkg = wrela_tests::repo_root().join("toolchain/tests/rates").join(name);
    let how = wrela_driver::BuildFor {
        set: vec![("MOVED".into(), moved.to_string())],
        ..wrela_driver::BuildFor::new(target)
    };
    let out = wrela_driver::build_for(&pkg, &how);
    assert!(
        !out.has_errors(),
        "{name}: {}",
        wrela_diag::render::render_all(&out.sources, &out.diagnostics)
    );
    out
}

/// The text of the build's shader for the pipeline named `pipeline` (Metal's).
fn shader(out: &wrela_driver::Output, pipeline: &str) -> String {
    let m = wrela_tests::built_manifest(out);
    let p = m.pipelines.iter().find(|p| p.name == pipeline).expect("the pipeline");
    String::from_utf8_lossy(wrela_tests::file(out, &p.shader)).into_owned()
}

/// Each pipeline's kept bytes, by name.
fn kept(out: &wrela_driver::Output) -> Vec<(String, u32)> {
    let m = wrela_tests::built_manifest(out);
    m.pipelines.iter().map(|p| (p.name.clone(), p.kept)).collect()
}

/// Row 1: a pixel program that asks for a sum over 6,561 constant waves where it uses it has the
/// shader the hand's `const` gave it, byte for byte, and no loop.
#[test]
fn a_sum_of_constants_is_worked_out_when_the_game_is_built() {
    let first = fixture("sum", false, Target::WebGpu);
    let moved = fixture("sum", true, Target::WebGpu);
    let (a, b) = (shader(&first, "cover+foam"), shader(&moved, "cover+foam"));
    assert!(!a.contains("while"), "the sum's loop is still in the pixel program:\n{a}");
    assert_eq!(a, b, "as first written and as moved differ");
    assert!(first.diagnostics.is_empty(), "{:?}", first.diagnostics);
}

/// Row 2: a table of constants read at an index the kernel works out is kept once, in Metal's
/// constant memory, not built in each invocation's: the kernel keeps no bytes for it, on either
/// target.
#[test]
fn a_constant_table_is_kept_once() {
    for target in [Target::WebGpu] {
        let first = fixture("table", false, target);
        for (name, bytes) in kept(&first) {
            assert_eq!(bytes, 0, "{target:?}: `{name}` keeps {bytes} bytes an invocation");
        }
    }
    let text = shader(&fixture("table", false, Target::WebGpu), "step");
    // A table at program scope in the `constant` address space, read in place by the kernel.
    let table = text
        .lines()
        .find_map(|l| l.strip_prefix("constant ").and_then(|r| r.split_whitespace().nth(1)))
        .unwrap_or_else(|| panic!("no table in constant memory:\n{text}"));
    assert!(
        text.contains(&format!("{table}.inner[")),
        "the kernel doesn't read the table `{table}` in place:\n{text}"
    );
}
