#!/usr/bin/env python3
"""Check both pinned Lean UTF-8 library source boundaries and their correspondence.

This is a reproducible source identity/transcription check, not a proof that
Lean's native extern implementations or compiler preserve these definitions.
The listed Rocq theorems prove the pure definitions' scanner correspondence.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PINS = {
    "leanprover/lean4:v4.35.0": {
        "directory": "leanprover--lean4---v4.35.0",
        "upstream": "upstream-con-leche",
        "files": {
            "Init/Prelude.lean": "390e6b57ead28cb821a65533b21357f2f02d0a1525602f5a1ce9ee3eeb81fd12",
            "Init/Data/String/Decode.lean": "5918a53dda9e731ca6508c9ffff485cee4a665256b83354bb799a2f15dcf0085",
            "Init/Data/String/Basic.lean": "444a567e4aeb1ed8d6ad8001941e3c4a14994c217d4a787e3e5119d4ab623de3",
            "Init/Data/String/Defs.lean": "d7f1e84682fb033a58cbfc2ff0b717924f2c2a8685688044f18f71d51fd3f471",
            "Init/Data/String/Bootstrap.lean": "23f245ddbf06875c7774527a1fd834bef96cd1ac95a63da57850b022093fc177",
        },
    },
    "leanprover/lean4:nightly-2026-10-20": {
        "directory": "leanprover--lean4-nightly---nightly-2026-10-20",
        "upstream": "upstream-con-agua",
        "files": {
            "Init/Prelude.lean": "3344cf9b303feb42a03da1c25e397c452829f4fa326cd0a8ba96b778f753ba97",
            "Init/Data/String/Decode.lean": "023556bfa2af353c37fef915f723c21e167ae671b1ecb07be2729d26cdb58d43",
            "Init/Data/String/Basic.lean": "e6ddcfd31d368e032e5492a146803eb2f5b83f931d7aab8d236b22f0ed329005",
            "Init/Data/String/Defs.lean": "d7beb22f6ac68d9550cecd9b74e733c862c0c6a59dc40542ba106f732ba81eb8",
            "Init/Data/String/Bootstrap.lean": "23f245ddbf06875c7774527a1fd834bef96cd1ac95a63da57850b022093fc177",
        },
    },
}
DECLARATIONS = {
    "Init/Prelude.lean": ["Char.ofNatAux", "Char.ofNat", "Char.utf8Size", "String.utf8EncodeChar", "List.utf8Encode"],
    "Init/Data/String/Decode.lean": [
        "parseFirstByte", "assemble₁", "verify₁", "assemble₂Unchecked", "assemble₂", "verify₂",
        "assemble₃Unchecked", "assemble₃", "verify₃", "assemble₄Unchecked", "assemble₄", "verify₄",
        "ByteArray.utf8DecodeChar?", "ByteArray.validateUTF8At", "utf8ByteSize",
    ],
    "Init/Data/String/Basic.lean": ["ByteArray.utf8Decode?", "ByteArray.validateUTF8", "String.fromUTF8?"],
    "Init/Data/String/Defs.lean": ["String.fromUTF8", "String.toUTF8"],
    "Init/Data/String/Bootstrap.lean": ["push", "singleton"],
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def declaration(text, name):
    matches = list(re.finditer(r"^(?:@\[[^\n]*\]\s*)?(?:public )?(?:noncomputable )?def " + re.escape(name) + r"(?=\s|:)", text, re.M))
    if len(matches) != 1:
        raise ValueError((name, "expected one definition", len(matches)))
    start = matches[0].start()
    end = text.find("\n\n", start)
    body = text[start:end if end >= 0 else len(text)].split("\nwhere finally", 1)[0]
    return {"line": text.count("\n", 0, start) + 1, "computational_text_sha256": sha(body.encode()), "text": body}


def normalize(body):
    body = re.sub(r"isInvalidContinuationByte ([a-z])\b", r"!\1.isUTF8ContinuationByte", body)
    body = re.sub(r"^@\[[^\n]*\]\s*", "", body)
    # Lean's borrowed-reference annotation changes calling convention, not
    # the pure function value proved here. Native code is outside this check.
    return body.replace("@& ", "")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--toolchains", type=Path, default=Path.home() / ".elan/toolchains")
    args = parser.parse_args()
    versions = {}
    for pin, config in PINS.items():
        actual_pin = (ROOT.parent / config["upstream"] / "lean-toolchain").read_text().strip()
        if actual_pin != pin:
            raise ValueError((config["upstream"], actual_pin, pin))
        sources = args.toolchains / config["directory"] / "src/lean"
        declarations = {}
        for name, digest in config["files"].items():
            raw = (sources / name).read_bytes()
            if sha(raw) != digest:
                raise ValueError((pin, name, "source hash mismatch"))
            text = raw.decode()
            for symbol in DECLARATIONS[name]:
                declarations[symbol] = {"file": name, **declaration(text, symbol)}
        helper = "isInvalidContinuationByte" if pin.endswith("v4.35.0") else "_root_.UInt8.isUTF8ContinuationByte"
        declarations[helper] = {"file": "Init/Data/String/Decode.lean", **declaration((sources / "Init/Data/String/Decode.lean").read_text(), helper)}
        decision = "instance {b : ByteArray} : Decidable b.IsValidUTF8 :=\n  decidable_of_iff (b.validateUTF8 = true) ByteArray.validateUTF8_eq_true_iff"
        basic = (sources / "Init/Data/String/Basic.lean").read_text()
        if basic.count(decision) != 1:
            raise ValueError((pin, "UTF8 validity decision no longer delegates to validateUTF8"))
        declarations["ByteArray.IsValidUTF8.decision"] = {
            "file": "Init/Data/String/Basic.lean", "line": basic[:basic.index(decision)].count("\n") + 1,
            "computational_text_sha256": sha(decision.encode()), "text": decision,
        }
        versions[pin] = {"files": config["files"], "declarations": declarations}
    old, new = (versions[p]["declarations"] for p in PINS)
    equal = []
    for name in sum(DECLARATIONS.values(), []):
        if normalize(old[name]["text"]) != normalize(new[name]["text"]):
            raise ValueError((name, "computational definition changed beyond the reviewed continuation complement"))
        equal.append(name)
    for version in versions.values():
        for declaration_data in version["declarations"].values():
            del declaration_data["text"]
    print(json.dumps({
        "status": "passed",
        "kind": "pinned source identity and computational-definition comparison",
        "versions": versions,
        "same_pure_definitions_after_reviewed_normalizations": equal,
        "normalizations": ["proved negative/positive continuation helper complement", "erasure of borrowed-reference calling-convention annotation"],
        "continuation_complement_theorem": "ScanUtf8ByteClass.invalid_complement",
        "decoder_theorem": "ScanUtf8Library.decode_source",
        "validator_theorem": "ScanUtf8Library.validate_source",
        "encoder_theorem": "ScanUtf8Encode.encode_source",
        "escape_character_theorem": "ScanUtf8Encode.escape_char",
        "complete_string_theorem": "ScanFastLibraryString.word64_refines",
        "scope": "Both pinned pure Lean library decoder/validator definitions, including exact masks, UInt32 assembly, malformed-input guards and actual cursor advances, are transcribed and proved equal to Scan.decodeUTF8/Scan.validUTF8 for byte-bounded lists. Character conversion, exact modulo-byte encoding and the UTF8 validity decision feed the complete modular string scanner with the original encoded byte representation. Native extern and compiled-runtime correctness are separate obligations.",
    }, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
