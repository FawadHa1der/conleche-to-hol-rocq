"""Check both selected reader literals and transfers against the pinned PIE."""
from hashlib import sha256
import json
from pathlib import Path
import re


def need(condition, label):
    if not condition:
        raise ValueError(label)


def check():
    root = Path(__file__).resolve().parents[4]
    rocq = root / "rocq"
    manifest = root / "verification/cloud/evidence/x64-whole-layout-v1/layout.json"
    raw = manifest.read_bytes()
    need(sha256(raw).hexdigest() == "46e6a472d87d75571260418841faae783fdea9d8ab85101c6ba00c7346cf2314",
         "layout")
    layout = json.loads(raw)
    text = Path("/workspace/.proof-native/x64-whole-layout-v1/text.bin").read_bytes()
    need(sha256(text).hexdigest() == layout["tables_sha256"]["text.bin"], "text")
    start = 2436475
    error = 1763547
    offset = start - layout["text_virtual_address"]
    for module, key, address in [("X64RomNamesBytes", "romNamePC", start),
                                 ("X64CheckAPinBytes", "pinErrorPC", error)]:
        need(f"Definition {key} b := W (b + {address})." in (rocq / (module + ".v")).read_text(), key)
    for module, key, pos, size in [("X64RomNameBytes", "romNameBytes", 0, 148),
                                   ("X64RomChildBytes", "childTail", 948, 5)]:
        src = (rocq / (module + ".v")).read_text()
        data, = re.findall(r"Definition " + key + r" : list Z := \[([\s\d;]+)\]\.", src)
        literal = bytes(map(int, data.split(";")))
        need(len(literal) == size and literal == text[offset+pos:offset+pos+size], key)
        print(key, start + pos, size, sha256(literal).hexdigest())
    rows = re.findall(r"^Lemma op_(\d+) b : Row b (\d+) (\d+) (.+)\.$", src, re.M)
    steps = (rocq / "X64RomChildReturn.v").read_text()
    used = re.findall(r"\(op_(\d+) b\)", steps)
    need(len(rows) == 10 and [r[0] for r in rows] == used, "steps")
    index = 79
    branches = []
    for name, here, width, op in rows:
        need(name == here and int(here) == index and 0 < int(width) <= 15, name)
        after = index + int(width)
        piece = text[offset+index:offset+after]
        if "Jump" in op:
            destination = after + int.from_bytes(piece[-4:], "little", signed=True)
            branches.append((index, start + destination))
            if index == 99:
                need(piece[:2] == b"\x0f\x86" and start + destination == error
                     and op == "(pinErrorPC b) (JumpIf CBE EmptyString)", "JBE")
            else:
                need(piece[0] == 233 and destination == 948
                     and op == "(romNameOffset b 948) (Jump EmptyString)", "JMP")
                after = destination
        index = after
    need(index == 953 and len(branches) == 2 and rows[-1][-1].endswith(" Ret"), "end")
    call = text[offset+143:offset+148]
    need(call[0] == 232 and int.from_bytes(call[1:], "little", signed=True) == -148, "CALL")
    print(len(rows), "instructions, rel32 destinations", branches, "saved PC", start+148)
    print("Source comparison only. proof_acceptance=false full_port_complete=false")


if __name__ == "__main__":
    check()
