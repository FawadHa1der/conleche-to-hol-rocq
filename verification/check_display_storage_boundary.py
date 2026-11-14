#!/usr/bin/env python3
"""Check pure String storage constructors and byte-backed display lowering.

Native allocation, reference-counted mutation, externs and compiler execution
remain separate from these pure source definitions.
"""
import hashlib
import json
from pathlib import Path
from check_utf8_library_boundary import PINS
from check_string_iteration_boundary import contains

ROOT = Path(__file__).resolve().parents[1]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    versions = {}
    for pin, cfg in PINS.items():
        base = Path.home() / ".elan/toolchains" / cfg["directory"] / "src/lean"
        assert (ROOT.parent / cfg["upstream"] / "lean-toolchain").read_text().strip() == pin
        paths = ["Init/Prelude.lean", "Init/Data/String/Defs.lean"]
        for p in paths:
            assert sha(base / p) == cfg["files"][p], (pin, p)
        prelude = (base / paths[0]).read_text()
        defs = (base / paths[1]).read_text().replace("@& ", "")
        contains(prelude, """noncomputable def List.utf8Encode (l : List Char) : ByteArray :=
          l.flatMap String.utf8EncodeChar |>.toByteArray""")
        contains(prelude, "| intro (m : List Char) (hm : Eq b (List.utf8Encode m))")
        contains(prelude, """def String.ofList (data : List Char) : String :=
          ⟨List.utf8Encode data, .intro data rfl⟩""")
        contains(defs, """def String.append (s : String) (t : String) : String where
          toByteArray := s.toByteArray ++ t.toByteArray
          isValidUTF8 := s.isValidUTF8.append t.isValidUTF8""")
        versions[pin] = {p: cfg["files"][p] for p in paths}
    storage = (ROOT / "rocq/StringStorage.v").read_text()
    contains(storage, "Definition Encoded:=ScanUtf8Encode.encodeList.")
    contains(storage, r"Definition Valid bytes:=exists cs,Forall ScanUtf8Roundtrip.Scalar cs/\bytes=Encoded cs.")
    acc = (ROOT / "rocq/DisplayByteStorage.v").read_text()
    contains(acc, """Definition piece a p raw:=match DisplayStringCursor.length p with
      |None=>None|Some size=>Some(if full a||(DisplayAccumulator.maxLen<?len a+size)then
      mkAcc(out a)(len a)(dropped a+raw)true else
      mkAcc(out a++p)(len a+size)(dropped a)(full a))end.""")
    contains(acc, "Definition chars a input:=StringCursorFold.fold(fun a c=>put a(StringStorage.Encoded[c])1)input a.")
    contains(acc, "Definition escaped a close input:=StringCursorFold.fold(fun a c=>put a(StringStorage.Encoded(DisplayEscape.escapeOne close c))1)input a.")
    contains(acc, """Definition str input:=option_map(fun a=>finish(put a(StringStorage.Encoded[34])0))
      (escaped(put empty(StringStorage.Encoded[34])0)34 input).""")
    name = (ROOT / "rocq/DisplayByteName.v").read_text()
    contains(name, """Definition component a bytes:=match DisplayStringCursor.idShaped bytes with
      |None=>None|Some true=>DisplayByteStorage.chars a bytes
      |Some false=>option_map(fun a=>DisplayByteStorage.put a(StringStorage.Encoded[187])0)
      (DisplayByteStorage.escaped(DisplayByteStorage.put a(StringStorage.Encoded[171])0)187 bytes)end.""")
    contains(name, """Definition render n:=match n with
      |NAnon=>Some(StringStorage.Encoded(ScanTypes.bytes("[anonymous]"%string)))
      |_=>option_map(fun a=>DisplayByteStorage.finish(fst a))
      (fold(DisplayName.componentList n[])(DisplayByteStorage.empty,true))end.""")
    modules = ["ScanDecodedScalars", "StringStorage", "DisplayByteStorage", "DisplayByteName", "DisplayScalarValues"]
    print(json.dumps({
        "status": "passed", "versions": versions,
        "rocq_sources": {f"rocq/{n}.v": sha(ROOT / "rocq" / f"{n}.v") for n in modules},
        "endpoints": ["ScanDecodedScalars.decoded", "StringStorage.decoded", "StringStorage.encoding_injective", "DisplayByteStorage.piece_lift", "DisplayByteStorage.quoted_bytes", "DisplayByteName.rendered", "DisplayScalarValues.quoted_storage", "DisplayScalarValues.name_storage"],
        "scope": "Pure String UTF8 storage, decoded lengths and byte append underpin complete byte-backed quoted-string and name rendering. Every scalar piece excludes the erased invalid-String fallback; output bytes equal the encoding of the checked character-level display, including numeric components, cap, escapes and elision counts. Outputs themselves satisfy the source String storage invariant. Native allocation/mutation/extern/compiler correctness and full runtime output execution remain separate.",
    }, indent=2))


if __name__ == "__main__":
    main()
