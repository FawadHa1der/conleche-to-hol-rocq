"""Check arena cursor and length loads against the pinned checker PIE."""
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
    need(instruction_width(458) == 2 and text[offset+458:offset+460] == bytes.fromhex("740a")
         and "sc_pc : pc v = romNameOffset b 470;" in (rocq / "X64RomScanRun.v").read_text(),
         "previous JE and saved PC")
    src = (rocq / "X64RomArenaBytes.v").read_text()
    need("Definition arenaBlock := MkBlock 470 arenaBytes." in src, "block start")
    data, = re.findall(r"Definition arenaBytes : list Z := \[([\s\d;]+)\]\.", src)
    literal = bytes(map(int, data.split(";")))
    need(len(literal) == 119 and literal == text[offset+470:offset+589], "arenaBytes")
    print("arenaBytes", start+470, len(literal), sha256(literal).hexdigest())
    rows = re.findall(r"^Lemma op_(\d+) b : BlockRow arenaBlock b (\d+) (\d+) (.+)\.$", src, re.M)
    steps = (rocq / "X64RomArenaSteps.v").read_text()
    used = [int(i) for i in re.findall(r"\(op_(\d+) b\)", steps)]
    path = [470, 477, 482, 487, 491, 496, 506, 511, 516, 521, 525, 533, 538,
            550, 555, 559, 567, 572, 577]
    need([int(r[0]) for r in rows] == sorted(path + [540, 545, 579, 584])
         and sorted(used) == path, "decoded rows and capacity path")
    transfers = {
        538: ("73", "JumpIf CAE", start+550),
        540: ("e9", "Jump", error),
        545: ("e9", "Jump", start+776),
        577: ("73", "JumpIf CAE", start+589),
        579: ("e9", "Jump", error),
        584: ("e9", "Jump", start+776),
    }
    destinations = {}
    index = 470
    for name, here, width, op in rows:
        need(name == here and int(here) == index and int(width) == instruction_width(index), name)
        after = index + int(width)
        piece = text[offset+index:offset+after]
        if index in transfers:
            prefix, condition, target = transfers[index]
            opcode = bytes.fromhex(prefix)
            disp_bytes = piece[len(opcode):]
            need(piece.startswith(opcode) and len(disp_bytes) == (1 if width == "2" else 4),
                 f"transfer opcode {name}")
            displacement = int.from_bytes(disp_bytes, "little", signed=True)
            destination = start + after + displacement
            term = "pinErrorPC b" if target == error else f"romNameOffset b {target-start}"
            need(destination == target and op == f"({term}) ({condition} EmptyString)",
                 f"transfer target {name}")
            instruction_width(destination-start)
            destinations[index] = destination
        else:
            need(op.startswith("(W 0) ") and "Jump" not in op and "Call" not in op,
                 f"non-branch {index}")
        index = after
    need(index == 589 and destinations.keys() == transfers.keys(), "complete block")
    driver = (rocq / "X64DriverRomArena.v").read_text()
    need("drive numericExecute 187 y bits" in driver and "Extended G 168 19" in driver
         and f"U (pc v) = b + {start+589}" in driver, "driver composition")
    print(len(rows), "decoded rows,", len(path), "executed, transfer targets", destinations)
    cursor = int.from_bytes(text[offset+473:offset+477], "little", signed=True)
    lengths = [int.from_bytes(text[offset+i+4:offset+i+8], "little", signed=True)
               for i in (525, 559)]
    mask = int.from_bytes(text[offset+498:offset+506], "little")
    need(cursor == 43072 and lengths == [1496, 1496] and mask == (1 << 40)-1,
         "cursor, length displacements and low index mask")
    print("control displacement", cursor, "length displacements", lengths, "mask", mask)
    print("Source comparison only. proof_acceptance=false full_port_complete=false")


if __name__ == "__main__":
    check()
