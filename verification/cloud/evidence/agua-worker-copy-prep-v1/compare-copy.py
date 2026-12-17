"""Check Copy8W descriptor guards and pointers against the pinned checker PIE."""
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
    need(instruction_width(577) == 2 and text[offset+577:offset+579] == bytes.fromhex("730a")
         and "ar_pc : pc v = romNameOffset b 589;" in (rocq / "X64RomArenaRun.v").read_text(),
         "previous JAE and saved PC")
    src = (rocq / "X64RomCopyPrepBytes.v").read_text()
    need("Definition prepBlock := MkBlock 589 prepBytes." in src, "block start")
    segment = bytearray()
    for file, name in [("Span", "span"), ("Scan", "scan"), ("Arena", "arena"),
                       ("CopyPrep", "prep")]:
        module = (rocq / f"X64Rom{file}Bytes.v").read_text()
        data, = re.findall(rf"Definition {name}Bytes : list Z := \[([\s\d;]+)\]\.", module)
        octets = bytes(map(int, data.split(";")))
        begin = 279 + len(segment)
        need(f"MkBlock {begin} {name}Bytes." in module, name)
        segment.extend(octets)
    need(len(segment) == 428 and segment == text[offset+279:offset+707], "consecutive segment")
    print("segment", start+279, len(segment), sha256(segment).hexdigest())
    rows = re.findall(r"^Lemma op_(\d+) b : BlockRow prepBlock b (\d+) (\d+) (.+)\.$", src, re.M)
    steps = (rocq / "X64RomCopyPrepSteps.v").read_text() + (rocq / "X64RomCopyPrepRun.v").read_text()
    used = [int(i) for i in re.findall(r"\(op_(\d+) b\)", steps)]
    path = [589, 596, 601, 607, 612, 617, 623, 627, 632, 635, 638, 643, 647,
            651, 654, 661, 666, 672, 677, 682, 688, 692, 697, 701, 704]
    need([int(r[0]) for r in rows] == path and sorted(used) == path, "full preparation path")
    transfers = {i: ("0f82", "JumpIf CB", error) for i in (601, 617, 666, 682)}
    destinations = {}
    index = 589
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
    need(index == 707 and destinations.keys() == transfers.keys(), "complete block")
    driver = (rocq / "X64DriverRomCopyPrep.v").read_text()
    need("drive numericExecute 212 y bits" in driver and "Extended G 187 25" in driver
         and f"U (pc v) = b + {start+707}" in driver, "driver composition")
    print(len(rows), "decoded rows,", len(path), "executed, transfer targets", destinations)
    need("joined span (joined scanBlock (joined arenaBlock prepBlock))" in driver,
         "driver uses the consecutive segment")
    print("Source comparison only. proof_acceptance=false full_port_complete=false")


if __name__ == "__main__":
    check()
