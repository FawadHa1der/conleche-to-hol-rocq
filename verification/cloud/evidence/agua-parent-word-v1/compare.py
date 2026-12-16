"""Compare the first parent word read to the pinned checker PIE. No proof credit."""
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

    need(f"Definition romNamePC b := W (b + {start})." in (rocq / "X64RomNamesBytes.v").read_text(),
         "rom_name start")
    error = 1763547
    need(f"Definition pinErrorPC b := W (b + {error})." in (rocq / "X64CheckAPinBytes.v").read_text(),
         "ca_error")
    need(instruction_width(200) == 2 and text[offset+200:offset+202] == bytes([0x73, 7]) and
         "pr_pc : pc v = romNameOffset b 209;" in (rocq / "X64RomParentSteps.v").read_text(),
         "previous JAE and saved PC")
    src = (rocq / "X64RomWordBytes.v").read_text()
    data, = re.findall(r"Definition wordBytes : list Z := \[([\s\d;]+)\]\.", src)
    literal = bytes(map(int, data.split(";")))
    need(len(literal) == 70 and literal == text[offset+209:offset+279], "wordBytes")
    print("wordBytes", start+209, len(literal), sha256(literal).hexdigest())
    rows = re.findall(r"^Lemma op_(\d+) b : WordRow b (\d+) (\d+) (.+)\.$", src, re.M)
    load = (rocq / "X64RomWordLoad.v").read_text()
    save = (rocq / "X64RomWordSteps.v").read_text()
    used = [re.findall(r"\(op_(\d+) b\)", part) for part in (load, save)]
    need([len(part) for part in used] == [9, 5] and [r[0] for r in rows] == used[0]+used[1],
         "9 load and 5 spill/dispatch steps")
    transfers = {225: (0x82, "CB", error, "pinErrorPC b"),
                 238: (0x87, "CA", error, "pinErrorPC b"),
                 273: (0x85, "CNE", start+855, "romNameOffset b 855")}
    destinations = {}
    index = 209
    for name, here, width, op in rows:
        need(name == here and int(here) == index and int(width) == instruction_width(index), name)
        after = index + int(width)
        piece = text[offset+index:offset+after]
        if index in transfers:
            opcode, condition, target, term = transfers[index]
            need(len(piece) == 6 and piece[:2] == bytes([0x0f, opcode]), f"rel32 opcode {name}")
            displacement = int.from_bytes(piece[2:], "little", signed=True)
            destination = start + after + displacement
            need(destination == target and op == f"({term}) (JumpIf {condition} EmptyString)",
                 f"rel32 target {name}")
            instruction_width(destination-start)
            destinations[index] = destination
        else:
            need(op.startswith("(W 0) ") and "Jump" not in op and "Call" not in op,
                 f"non-branch {index}")
        index = after
    need(index == 279 and destinations.keys() == transfers.keys(), "complete block")
    instruction_width(index)
    driver = (rocq / "X64DriverRomWord.v").read_text()
    need("drive numericExecute 124 y bits" in driver and "drive_more numericExecute 110 14" in driver
         and f"U (pc v) = b + {start+279}" in driver, "driver composition")
    print(len(rows), "instructions, rel32 destinations", destinations)
    print("Source comparison only. proof_acceptance=false full_port_complete=false")


if __name__ == "__main__":
    check()
