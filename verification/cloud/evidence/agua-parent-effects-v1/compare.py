"""Compare the two guards and their surrounding instructions to the pinned PIE."""
from bisect import bisect_right
from hashlib import sha256
import json
from pathlib import Path
import re
from struct import unpack


def need(condition, label):
    if not condition:
        raise ValueError(label)


def check():
    root = Path(__file__).resolve().parents[4]
    rocq = root / "rocq"
    raw = (root / "verification/cloud/evidence/x64-whole-layout-v1/layout.json").read_bytes()
    need(sha256(raw).hexdigest() == "46e6a472d87d75571260418841faae783fdea9d8ab85101c6ba00c7346cf2314",
         "layout")
    layout = json.loads(raw)
    need(layout["elf_sha256"] == "1f435d5f40e0648523c830f0c00c7e3c788df4f9b315cf17f76f24965f1fa9a6",
         "PIE digest")

    def table(name):
        data = (Path("/workspace/.proof-native/x64-whole-layout-v1") / name).read_bytes()
        need(sha256(data).hexdigest() == layout["tables_sha256"][name], name)
        return data

    text = table("text.bin")
    widths = table("widths.u8")
    need(len(widths) == layout["directives"], "directive count")
    starts = unpack(f"<{len(widths)+1}I", table("offsets.u32le"))
    start = 2436475
    offset = start - layout["text_virtual_address"]

    def instruction_width(relative):
        cursor = offset + relative
        # Aliased labels have zero width and precede their instruction.
        k = bisect_right(starts, cursor) - 1
        need(0 <= k < len(widths) and starts[k] == cursor and
             0 < widths[k] <= 15 and starts[k+1] == cursor + widths[k],
             f"instruction boundary at rom_name+{relative}")
        return widths[k]

    need(instruction_width(143) == 5 and text[offset+143] == 0xe8 and
         int.from_bytes(text[offset+144:offset+148], "little", signed=True) == -148,
         "recursive call returning to parentBytes")
    need(f"Definition romNamePC b := W (b + {start})." in (rocq / "X64RomNamesBytes.v").read_text(),
         "rom_name start")
    need("Definition afterParentCall b := romNameOffset b 148." in (rocq / "X64RomNameBytes.v").read_text(),
         "saved reader PC")
    src = (rocq / "X64RomParentBytes.v").read_text()
    data, = re.findall(r"Definition parentBytes : list Z := \[([\s\d;]+)\]\.", src)
    literal = bytes(map(int, data.split(";")))
    need(len(literal) == 54 and literal == text[offset+148:offset+202], "parentBytes")
    print("parentBytes", start+148, len(literal), sha256(literal).hexdigest())
    rows = re.findall(r"^Lemma op_(\d+) b : ParentRow b (\d+) (\d+) (.+)\.$", src, re.M)
    steps = (rocq / "X64RomParentSteps.v").read_text()
    used = re.findall(r"\(op_(\d+) b\)", steps)
    need(len(rows) == 12 and [r[0] for r in rows] == used, "steps")
    guards = {184: (0x77, "CA", 202), 200: (0x73, "CAE", 209)}
    index = 148
    destinations = {}
    for name, here, width, op in rows:
        need(name == here and int(here) == index and int(width) == instruction_width(index), name)
        after = index + int(width)
        piece = text[offset+index:offset+after]
        if index in guards:
            opcode, condition, target = guards[index]
            need(len(piece) == 2 and piece[0] == opcode, "rel8 opcode")
            destination = after + int.from_bytes(piece[1:], "little", signed=True)
            need(destination == target and op ==
                 f"(romNameOffset b {target}) (JumpIf {condition} EmptyString)", f"transfer {index}")
            instruction_width(destination)
            destinations[index] = start + destination
        else:
            need("Jump" not in op and op.startswith("(W 0) "), f"non-branch {index}")
        index = after
    need(index == 202 and destinations.keys() == guards.keys(), "complete block")
    driver = (rocq / "X64DriverRomParent.v").read_text()
    need("drive numericExecute 110 y bits" in driver and "drive_more numericExecute 98 12" in driver
         and f"U (pc v) = b + {start+209}" in driver, "driver composition")
    print(len(rows), "instructions, rel8 destinations", destinations)
    print("Source comparison only. proof_acceptance=false full_port_complete=false")


if __name__ == "__main__":
    check()
