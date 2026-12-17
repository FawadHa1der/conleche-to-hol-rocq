"""Check Copy8W two-iteration loop against the pinned checker PIE."""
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
    need(instruction_width(704) == 3 and text[offset+704:offset+707] == bytes.fromhex("4889c2")
         and "cp_pc : pc v = romNameOffset b 707;" in (rocq / "X64RomCopyPrepRun.v").read_text(),
         "previous MOV and saved PC")
    src = (rocq / "X64RomCopyBytes.v").read_text()
    segment = bytearray()
    for file, name in [("Span", "span"), ("Scan", "scan"), ("Arena", "arena"),
                       ("CopyPrep", "prep"), ("Copy", "copy")]:
        module = (rocq / f"X64Rom{file}Bytes.v").read_text()
        data, = re.findall(rf"Definition {name}Bytes : list Z := \[([\s\d;]+)\]\.", module)
        octets = bytes(map(int, data.split(";")))
        begin = 279 + len(segment)
        need(f"MkBlock {begin} {name}Bytes." in module, name)
        segment.extend(octets)
    need(len(segment) == 470 and segment == text[offset+279:offset+749], "consecutive segment")
    print("segment", start+279, len(segment), sha256(segment).hexdigest())
    need(len(octets) == 42 and begin == 707, "copy block size")
    print("loop", start+707, len(octets), sha256(octets).hexdigest())
    rows = re.findall(r"^Lemma op_(\d+) b : BlockRow copyBlock b (\d+) (\d+) (.+)\.$", src, re.M)
    steps = (rocq / "X64RomCopySteps.v").read_text()
    used = [int(i) for i in re.findall(r"\(op_(\d+) b\)", steps)]
    setup = [707, 712, 715, 720, 725]
    body = [727, 731, 734, 738, 742, 747]
    path = setup + body + body
    need([int(r[0]) for r in rows] == setup + body and sorted(used) == setup + body + [747],
         "instruction references")
    transfers = {725: ("73", "JumpIf CAE", 749), 747: ("72", "JumpIf CB", 727)}
    afters = {}
    index = 707
    for name, here, width, op in rows:
        need(name == here and int(here) == index and int(width) == instruction_width(index), name)
        after = index + int(width)
        piece = text[offset+index:offset+after]
        if index in transfers:
            prefix, condition, target = transfers[index]
            displacement = int.from_bytes(piece[1:], "little", signed=True)
            need(int(width) == 2 and piece[0] == int(prefix, 16) and after + displacement == target
                 and op == f"(romNameOffset b {target}) ({condition} EmptyString)",
                 f"transfer {name}")
            instruction_width(target)
            afters[index] = {target, after}
        else:
            need(op.startswith("(W 0) ") and "Jump" not in op and "Call" not in op,
                 f"non-branch {index}")
            afters[index] = {after}
        index = after
    need(index == 749, "complete block")
    for here, nxt in zip(path, path[1:] + [749], strict=True):
        need(nxt in afters[here], f"invalid edge at {here}")
    driver = (rocq / "X64DriverRomCopy.v").read_text()
    need("drive numericExecute 229 y bits" in driver and "Extended G 212 17" in driver
         and f"U (pc v) = b + {start+749}" in driver, "driver composition")
    print(len(rows), "decoded rows,", len(path), "executed in the intended path", path)
    print("Source comparison only. proof_acceptance=false full_port_complete=false")


if __name__ == "__main__":
    check()
