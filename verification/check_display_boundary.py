#!/usr/bin/env python3
"""Check source identities and character-list display transcriptions.

String storage/iteration and full name/diagnostic composition are separate
from these character-list accumulator and escaping proofs.
"""
import hashlib
import json
import re
from pathlib import Path
from check_utf8_library_boundary import PINS
from check_scan_error_render_boundary import compact

ROOT = Path(__file__).resolve().parents[1]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
NAME_SHA = "a686507d5d5dfeff2f5c0fc16c1a4827ce52c7524617974f7031b2657e8e1f75"
CHAR_SHA = "eb172f2a018dae3fcfe1f1d13d3a20f95604781e2cd9d2fee496e35141c5b2fe"


def body(text, name):
    found = re.findall(r"^def " + re.escape(name) + r"(?=\s|:).*?(?=\n\n)", text, re.M | re.S)
    assert len(found) == 1, name
    return found[0]


def rocq(text, name):
    return re.search(r"Definition " + name + r"\b(.*?)\.\n", text, re.S).group(1)


def main():
    p = ROOT.parent / "upstream-con-leche/ConLeche/Kernel/Name.lean"
    assert sha(p) == NAME_SHA
    source = p.read_text()
    acc = (ROOT / "rocq/DisplayAccumulator.v").read_text()
    escape = (ROOT / "rocq/DisplayEscape.v").read_text()
    predicate = body(source, "Display.unsafeChar").split("let v := c.val\n", 1)[1].strip()
    predicate = re.sub(r"0x[0-9A-Fa-f]+", lambda m: str(int(m.group(), 16)), predicate)
    predicate = predicate.replace(" ≤ ", " <=? ").replace(" < ", " <? ").replace(" == ", " =? ")
    predicate = re.sub(r"(v|\d+) (<=\?|<\?|=\?) (v|\d+)", r"(\1 \2 \3)", predicate)
    assert compact(rocq(escape, "unsafeChar")) == compact("c := let v:=Z.of_nat c in (" + predicate + ")%Z")
    expected = {
        "Display.maxLen": "def Display.maxLen : Nat := 512",
        "Display.Acc.piece": """def Display.Acc.piece (a : Display.Acc) (p : String) (raw : Nat) : Display.Acc :=
  if a.full || a.len + p.length > Display.maxLen then
    { a with full := true, dropped := a.dropped + raw }
  else { a with out := a.out ++ p, len := a.len + p.length }""",
        "Display.Acc.chars": """def Display.Acc.chars (a : Display.Acc) (s : String) : Display.Acc :=
  s.foldl (fun a c => a.piece c.toString 1) a""",
        "Display.Acc.finish": """def Display.Acc.finish (a : Display.Acc) : String :=
  if a.full then a.out ++ s!"…[{a.dropped} more characters]" else a.out""",
        "Display.codeEscape": r'''def Display.codeEscape (c : Char) : String :=
  let ds := (Nat.toDigits 16 c.val.toNat).map Char.toUpper
  "\\u{" ++ String.ofList (List.replicate (4 - ds.length) '0' ++ ds) ++ "}"''',
        "Display.Acc.escaped": r'''def Display.Acc.escaped (a : Display.Acc) (close : Char) (s : String) : Display.Acc :=
  s.foldl (init := a) fun a c =>
    if c = '\\' then a.piece "\\\\" 1
    else if c = close || Display.unsafeChar c then a.piece (Display.codeEscape c) 1
    else a.piece c.toString 1''',
        "Display.str": r'''def Display.str (s : String) : String :=
  (((Display.Acc.mk "" 0 0 false).piece "\"" 0 |>.escaped '"' s).piece "\"" 0).finish''',
    }
    for name, text in expected.items():
        assert compact(body(source, name)) == compact(text), name
    for name, text in {
        "empty": " :=mkAcc [] 0 0 false",
        "maxLen": " :=512",
        "piece": """ a p raw:=if full a || (maxLen <? len a+length p) then
    mkAcc(out a)(len a)(dropped a+raw)true
  else mkAcc(out a++p)(len a+length p)(dropped a)(full a)""",
        "chars": " a s:=fold_left(fun a c=>piece a[c]1)s a",
        "finish": ' a:=if full a then out a++[8230;91]++ScanDecimalRender.digits(dropped a)++ScanTypes.bytes(" more characters]"%string)else out a',
    }.items():
        assert compact(rocq(acc, name)) == compact(text), name
    for name, text in {
        "upper": " c:=if (97<=?c)&&(c<=?122)then c-32 else c",
        "sourceUpper": " c:=if (97<=?c)&&(c<=?122)then Z.to_nat((Z.of_nat c+(65-97)mod 4294967296)mod 4294967296)%Z else c",
        "codeEscape": " c:=let ds:=map upper(ScanDecimalRender.toDigitsCore 16(S c)c[])in [92;117;123]++repeat 48(4-length ds)++ds++[125]",
        "escapeOne": " close c:=if c=?92 then [92;92]else if (c=?close)||unsafeChar c then codeEscape c else[c]",
        "escaped": " a close s:=fold_left(fun a c=>piece a(escapeOne close c)1)s a",
        "str": " s:=finish(piece(escaped(piece empty[34]0)34 s)[34]0)",
    }.items():
        assert compact(rocq(escape, name)) == compact(text), name
    for pin, cfg in PINS.items():
        assert (ROOT.parent / cfg["upstream"] / "lean-toolchain").read_text().strip() == pin
        q = Path.home() / ".elan/toolchains" / cfg["directory"] / "src/lean/Init/Data/Char/Basic.lean"
        assert sha(q) == CHAR_SHA, pin
        upper = body(q.read_text(), "toUpper").split("\nwhere finally", 1)[0]
        assert compact(upper) == compact("""def toUpper (c : Char) : Char :=
  if h : 'a'.val ≤ c.val ∧ c.val ≤ 'z'.val then
    ⟨c.val + ('A'.val - 'a'.val), ?_⟩
  else c""")
    print(json.dumps({"status": "passed", "upstream_name_sha256": NAME_SHA,
                      "pinned_char_basic_sha256": CHAR_SHA, "source_declarations": ["Display.unsafeChar", *expected],
                      "rocq_sources": {n: sha(ROOT / n) for n in ["rocq/DisplayAccumulator.v", "rocq/DisplayEscape.v"]},
                      "endpoints": ["DisplayAccumulator.chars_valid", "DisplayAccumulator.chars_full", "DisplayEscape.upper_refines", "DisplayEscape.codeEscape_ascii", "DisplayEscape.escaped_valid", "DisplayEscape.escaped_full"],
                      "scope": "Character-list transcription of exact display cap, output accumulation, dropped-character accounting, Unicode unsafe ranges, uppercase UInt32 arithmetic, codepoint escapes and quoted string control. String storage/iterator correspondence, full name rendering and complete frontend error rendering remain separate obligations."}, indent=2))


if __name__ == "__main__":
    main()
