#!/usr/bin/env python3
"""Check pinned pure String getters, byte-position iteration and display use.

The finite-loop transcription erases iterator wrappers and proof fields.
It does not certify Lean's native String externs or its compiler/runtime.
"""
import hashlib
import json
import re
from pathlib import Path
from check_utf8_library_boundary import PINS
from check_scan_error_render_boundary import compact

ROOT = Path(__file__).resolve().parents[1]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
ITERATE_SHA = "a31a38318e1bda9493819d72bc48294414ad37c6269a676120b66524088130ba"
EXTRA = {
    "leanprover/lean4:v4.35.0": {
        "Defs.lean": "d7f1e84682fb033a58cbfc2ff0b717924f2c2a8685688044f18f71d51fd3f471",
        "Length.lean": "b127ae3594da3d05f0ed2f528418b2b221e10f654591dd2ca65f5f946df73058",
    },
    "leanprover/lean4:nightly-2026-10-20": {
        "Defs.lean": "d7beb22f6ac68d9550cecd9b74e733c862c0c6a59dc40542ba106f732ba81eb8",
        "Length.lean": "9e5f70594b25c9d51bc370ff0794397930a4212b123f03c8f719034ef297b52f",
    },
}


def contains(source, fragment):
    assert compact(fragment) in compact(source), fragment


def main():
    versions = {}
    for pin, cfg in PINS.items():
        assert (ROOT.parent / cfg["upstream"] / "lean-toolchain").read_text().strip() == pin
        base = Path.home() / ".elan/toolchains" / cfg["directory"] / "src/lean"
        paths = {f"Init/Data/String/{f}": h for f, h in EXTRA[pin].items()}
        paths["Init/Data/String/Iterate.lean"] = ITERATE_SHA
        for name in ["Basic.lean", "Decode.lean"]:
            path = "Init/Data/String/" + name
            paths[path] = cfg["files"][path]
        for path, h in paths.items():
            assert sha(base / path) == h, (pin, path)
        text = {Path(p).name: (base / p).read_text() for p in paths}
        contains(text["Decode.lean"], """public def ByteArray.utf8DecodeChar (bytes : ByteArray) (i : Nat) (h : (utf8DecodeChar? bytes i).isSome) : Char :=
          (utf8DecodeChar? bytes i).get h""")
        contains(text["Basic.lean"], """def decodeChar (s : @& String) (byteIdx : @& Nat) (h : (s.toByteArray.utf8DecodeChar? byteIdx).isSome) : Char :=
          s.toByteArray.utf8DecodeChar byteIdx h""")
        contains(text["Basic.lean"], """def Slice.Pos.get {s : Slice} (pos : s.Pos) (h : pos ≠ s.endPos) : Char :=
          s.str.decodeChar (s.startInclusive.offset.byteIdx + pos.offset.byteIdx)
            ((Pos.Raw.isValidForSlice_iff_isSome_utf8DecodeChar?.1 pos.isValidForSlice).elim (by simp_all [Pos.ext_iff]) (·.2))""")
        contains(text["Basic.lean"], """def Slice.Pos.next {s : Slice} (pos : s.Pos) (h : pos ≠ s.endPos) : s.Pos where
          offset := pos.offset.increaseBy ((pos.byte h).utf8ByteSize pos.isUTF8FirstByte_byte)""")
        contains(text["Iterate.lean"], """step := fun ⟨⟨currPos⟩⟩ =>
          if h : currPos = s.endPos then pure (.deflate ⟨.done, by simp [h]⟩)
          else pure (.deflate ⟨.yield ⟨⟨currPos.next h⟩⟩ ⟨currPos, h⟩, by simp [h]⟩)""")
        contains(text["Iterate.lean"], """def positions (s : Slice) : Std.Iter (α := PosIterator s) { p : s.Pos // p ≠ s.endPos } :=
          s.positionsFrom s.startPos""")
        contains(text["Iterate.lean"], """def chars (s : Slice) :=
          Std.Iter.map (fun ⟨pos, h⟩ => pos.get h) (positions s)""")
        contains(text["Iterate.lean"], """def foldl {α : Type u} (f : α → Char → α) (init : α) (s : Slice) : α :=
          Std.Iter.fold f init (chars s)""")
        contains(text["Iterate.lean"], """def foldl {α : Type u} (f : α → Char → α) (init : α) (s : String) : α :=
          s.toSlice.foldl f init""")
        contains(text["Basic.lean"], """def String.Internal.toArray (b : String) : Array Char :=
          b.toByteArray.utf8Decode?.get (b.toByteArray.isSome_utf8Decode?_iff.2 b.isValidUTF8)""")
        contains(text["Basic.lean"], """def String.toList (s : String) : List Char := (String.Internal.toArray s).toList""")
        contains(text["Length.lean"], """def length (b : @& String) : Nat := b.toList.length""")
        contains(text["Defs.lean"], """def Slice.startPos (s : Slice) : s.Pos where offset := 0""")
        contains(text["Defs.lean"], """def Slice.endPos (s : Slice) : s.Pos where offset := s.rawEndPos""")
        versions[pin] = paths
    cursor = (ROOT / "rocq/StringCursorFold.v").read_text()
    for fragment in [
        "Definition get b i:=match ScanUtf8Cursor.charAt b i with Some c=>c|None=>0 end.",
        "Definition next b i:=i+ScanUtf8Size.byteSize(ScanCursor.byteAt b i).",
        """Fixpoint foldFuel {A:Type}(f:A->nat->A) fuel b i (acc:A):option A:=
          match fuel with |0=>None |S fuel=>if i=?List.length b then Some acc else
          foldFuel f fuel b(next b i)(f acc(get b i))end.""",
    ]:
        contains(cursor, fragment)
    display = (ROOT / "rocq/DisplayStringCursor.v").read_text()
    for fragment in [
        "Definition toList:=ScanUtf8Library.decode.",
        "Definition length b:=option_map(@List.length nat)(toList b).",
        "Definition chars a b:=StringCursorFold.fold(fun a c=>piece a[c]1)b a.",
        "Definition escaped a close b:=StringCursorFold.fold(fun a c=>piece a(DisplayEscape.escapeOne close c)1)b a.",
        "Definition idShaped b:=option_map DisplayIdentifier.idShaped(toList b).",
    ]:
        contains(display, fragment)
    print(json.dumps({
        "status": "passed", "versions": versions,
        "rocq_sources": {f"rocq/{n}.v": sha(ROOT / "rocq" / f"{n}.v") for n in ["StringCursorFold", "DisplayStringCursor", "ScanDecodedBytes", "DisplayParsedStrings"]},
        "endpoints": ["StringCursorFold.foldFuel_decoded", "StringCursorFold.get_present", "DisplayStringCursor.component_decoded", "DisplayStringCursor.str_decoded", "ScanDecodedBytes.valid", "DisplayParsedStrings.word64_name", "DisplayParsedStrings.word64_safety", "DisplayParsedStrings.word64_quotient", "DisplayParsedStrings.reconstructed_name"],
        "scope": "Pinned pure String decoding, length and finite position-iterator loop extraction, preserving exact end equality, first-byte width and decoded getter. The complete loop equals character-list fold on valid UTF8; its erased getter fallback is unreachable. This connects displayed input strings to the existing accumulator semantics. Actual word64 string-bearing fields and reconstructed name components discharge every validity/byte premise. Output String storage representation, native externs and compiler/runtime correspondence remain separate.",
    }, indent=2))


if __name__ == "__main__":
    main()
