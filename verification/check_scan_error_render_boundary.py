#!/usr/bin/env python3
"""Check pinned scanner messages and pure decimal-rendering transcriptions.

The check establishes source identity and the stated finite translations.
Rocq proves the numeric/byte and line-relative offset properties. Native
implemented_by/extern code and the compiler remain separate obligations.
"""
import hashlib
import json
import re
from pathlib import Path
from check_utf8_library_boundary import PINS

ROOT = Path(__file__).resolve().parents[1]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
compact = lambda s: re.sub(r'"(?:[^"\\]|\\.)*"|\s+', lambda m: m.group() if m.group().startswith('"') else "", s)
SOURCE_PINS = {
    "ConLeche/Frontend/Scan/Types.lean": "54c5eec69babd1d2d065696432ebd424c6f1e9e93c4aeb248c59433b4ff8586e",
    "ConLeche/Frontend/ExportC.lean": "c8d03e0252ef264cf5dfd5c0bb743434441f9e80f4004041148d9f0aa9c482f6",
    "ConLeche/Frontend/Stream.lean": "58a9dbd60b9ae17fd7ebfef42ca682234520152279eef8c33a0616109553f847",
}
LIBRARY_PINS = {
    "Init/Data/Repr.lean": {
        "leanprover/lean4:v4.35.0": "d61665f84f97f41c7d49a6e7746621dd6842878b127306ea67a27d706187ec15",
        "leanprover/lean4:nightly-2026-10-20": "d61665f84f97f41c7d49a6e7746621dd6842878b127306ea67a27d706187ec15",
    },
    "Init/Data/ToString/Basic.lean": {
        "leanprover/lean4:v4.35.0": "d8c0b0da1a266c6a178972cf023f8501d95feec972b86d13eb0924670ac9aabf",
        "leanprover/lean4:nightly-2026-10-20": "0c5ca0fa786c222643fdc5e7b698e9c1ed622b0265ec74f160c2c84af6151c72",
    },
}


def definition(text, name):
    found = re.findall(r"^(?:protected )?def " + re.escape(name) + r"(?=\s|:).*?(?=\n\n)", text, re.M | re.S)
    assert len(found) == 1, name
    return found[0]


def main():
    sources = {}
    for name, digest in SOURCE_PINS.items():
        p = ROOT.parent / "upstream-con-leche" / name
        assert sha(p) == digest, name
        sources[name] = p.read_text()
    source = definition(sources["ConLeche/Frontend/Scan/Types.lean"], "ErrTag.describe")
    messages = re.findall(r'\| \.(\w+) => "([^"\n]*)"', source)
    assert len(messages) == 19
    rocq = (ROOT / "rocq/ScanErrorRender.v").read_text()
    body = re.search(r"Definition describe tag := match tag with\n(.*?) end\.", rocq, re.S).group(1)
    expected = "\n".join('|' + name + '=>"' + text + '"' for name, text in messages)
    assert compact(body) == compact(expected), "exact error sentences"
    assert definition(sources["ConLeche/Frontend/Scan/Types.lean"], "ScanErr.render") == (
        'def ScanErr.render (e : ScanErr) : String :=\n  s!"{e.what.describe} (byte {e.offset})"')
    assert compact(re.search(r"Definition render tag offset :=(.*?)\.\n", rocq, re.S).group(1)) == compact(
        '(bytes(describe tag)++bytes" (byte "++ScanDecimalRender.reprBytes offset++bytes")")%list')
    offset_expr = "ScanErr.render ⟨e.offset - i.toNat, e.what⟩"
    counts = {name: text.count(offset_expr) for name, text in sources.items() if not name.endswith("Types.lean")}
    assert sorted(counts.values()) == [1, 2]
    export_model = (ROOT / "rocq/ExportC.v").read_text()
    assert "ConstructorIndex (name owner : Name) (actual expected : nat)" in export_model
    assert "ConstructorIndex n owner ci j" in export_model
    assert "constructor {j} of {T}" in sources["ConLeche/Frontend/ExportC.lean"]
    decimal = (ROOT / "rocq/ScanDecimalRender.v").read_text()
    fast = (ROOT / "rocq/ScanDecimalFast.v").read_text()
    versions = {}
    for pin, cfg in PINS.items():
        assert (ROOT.parent / cfg["upstream"] / "lean-toolchain").read_text().strip() == pin
        lib = Path.home() / ".elan/toolchains" / cfg["directory"] / "src/lean"
        for name, digests in LIBRARY_PINS.items():
            assert sha(lib / name) == digests[pin], (pin, name)
        assert sha(lib / "Init/Prelude.lean") == cfg["files"]["Init/Prelude.lean"]
        repr_source = (lib / "Init/Data/Repr.lean").read_text()
        chars = re.findall(r"if n = (\w+) then '(.)' else", definition(repr_source, "digitChar"))
        assert len(chars) == 16
        cases = [(int(n, 0) if n.startswith("0x") else int(n), ord(c)) for n, c in chars]
        assert [n for n, _ in cases] == list(range(16))
        expected_digit = " ".join(f"if n=?{n} then {c} else" for n, c in cases) + " 42"
        actual_digit = re.search(r"Definition digitChar n :=(.*?)\.", decimal, re.S).group(1)
        assert compact(actual_digit) == compact(expected_digit)
        assert compact(definition(repr_source, "toDigitsCore")) == compact('''def toDigitsCore (base : Nat) : Nat → Nat → List Char → List Char
  | 0,      _, ds => ds
  | fuel+1, n, ds =>
    let d  := digitChar <| n % base;
    let n' := n / base;
    if n' = 0 then d::ds
    else toDigitsCore base fuel n' (d::ds)''')
        actual_core = re.search(r"Fixpoint toDigitsCore base fuel n ds :=(.*?)\.", decimal, re.S).group(1)
        assert compact(actual_core) == compact('''match fuel with
  |0=>ds
  |S fuel=>let d:=digitChar(n mod base)in let q:=n/base in
    if q=?0 then d::ds else toDigitsCore base fuel q(d::ds) end''')
        assert compact(definition(repr_source, "toDigits")) == compact(
            "def toDigits (base : Nat) (n : Nat) : List Char := toDigitsCore base (n+1) n []")
        assert compact(definition(repr_source, "repr")) == compact(
            "protected def repr (n : Nat) : String := String.ofList (toDigits 10 n)")
        assert compact(definition(repr_source, "reprFast")) == compact("""def reprFast (n : Nat) : String :=
  if h : n < Nat.reprArray.size then Nat.reprArray.getInternal n h else
  if h : n < USize.size then (USize.ofNatLT n h).repr
  else String.ofList (toDigits 10 n)""")
        assert "List.range 128 |>.map (·.toUSize.repr) |> Array.mk" in repr_source
        assert "String.ofList (toDigits 10 n.toNat)" in repr_source
        assert "Definition wordRepr width n := ScanDecimalRender.reprBytes(n mod width)." in fast
        assert "Definition reprArray width := map(wordRepr width)(seq 0 128)." in fast
        assert compact(re.search(r"Definition reprFast width n :=(.*?)\.\n", fast, re.S).group(1)) == compact("""
  if n<?length(reprArray width)then nth n(reprArray width)[]else
  if n<?width then ScanDecimalRender.reprBytes n else ScanDecimalRender.reprBytes n""")
        assert "instance : ToString Nat :=\n  ⟨fun n => Nat.repr n⟩" in (lib / "Init/Data/ToString/Basic.lean").read_text()
        assert definition((lib / "Init/Prelude.lean").read_text(), "String.ofList") == (
            "def String.ofList (data : List Char) : String :=\n  ⟨List.utf8Encode data, .intro data rfl⟩")
        assert "Definition digits n := toDigitsCore 10(S n)n[]." in decimal
        assert "Definition reprBytes n := ScanUtf8Encode.encodeList(digits n)." in decimal
        versions[pin] = {"files": {name: digests[pin] for name, digests in LIBRARY_PINS.items()},
                         "pure_decimal_definitions": ["digitChar", "toDigitsCore", "toDigits", "Nat.repr", "ToString Nat", "String.ofList", "reprArray", "Nat.reprFast", "USize.repr pure body"]}
    print(json.dumps({"status": "passed", "source_pins": SOURCE_PINS, "versions": versions,
                      "exact_message_count": len(messages), "line_relative_render_sites": counts,
                      "rocq_sources": {n: sha(ROOT / n) for n in ["rocq/ScanDecimalRender.v", "rocq/ScanErrorRender.v", "rocq/ScanDecimalFast.v", "rocq/ExportC.v", "rocq/ExportDiagnosticFields.v"]},
                      "endpoints": ["ScanDecimalRender.repr_value", "ScanDecimalRender.repr_bytes", "ScanErrorRender.line_relative", "ScanErrorRender.rendered_bytes", "ScanDecimalFast.word64_refines", "ExportDiagnosticFields.index_error_keeps_owner"],
                      "scope": "The source constructor-index diagnostic owner is retained in the structured error. Exact19 scanner error sentences, pure Nat.repr decimal control/character table, String.ofList byte encoding and the line-relative subtraction used at all three serial/stream scanner-error sites. The pure optimized reprFast memo/word branches also refine the same decimal bytes on64-bit addresses, erasing the value-preserving bounded ofNatLT constructor. USize.repr extern, compiler/native execution and full driver control remain separate obligations."}, indent=2))


if __name__ == "__main__":
    main()
