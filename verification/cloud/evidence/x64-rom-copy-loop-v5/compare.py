"""Check post-copy update and nstr arguments against the pinned checker PIE."""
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
    need(instruction_width(747) == 2 and text[offset+747:offset+749] == bytes.fromhex("72ea")
         and "copy_pc : pc v = romNameOffset b 749;" in (rocq / "X64RomCopyRun.v").read_text(),
         "previous JB and saved PC")
    src = (rocq / "X64RomCommitBytes.v").read_text()
    segment = bytearray()
    for file, name in [("Span", "span"), ("Scan", "scan"), ("Arena", "arena"),
                       ("CopyPrep", "prep"), ("Copy", "copy"), ("Commit", "commit")]:
        module = (rocq / f"X64Rom{file}Bytes.v").read_text()
        data, = re.findall(rf"Definition {name}Bytes : list Z := \[([\s\d;]+)\]\.", module)
        octets = bytes(map(int, data.split(";")))
        begin = 279 + len(segment)
        need(f"MkBlock {begin} {name}Bytes." in module, name)
        segment.extend(octets)
    need(len(segment) == 512 and segment == text[offset+279:offset+791], "consecutive segment")
    print("segment", start+279, len(segment), sha256(segment).hexdigest())
    need(len(octets) == 42 and begin == 749, "cursor block size")
    print("cursor", start+749, len(octets), sha256(octets).hexdigest())
    rows = re.findall(r"^Lemma op_(\d+) b : BlockRow commitBlock b (\d+) (\d+) (.+)\.$", src, re.M)
    steps = (rocq / "X64RomCommitSteps.v").read_text()
    used = [int(i) for i in re.findall(r"\(op_(\d+) b\)", steps)]
    path = [749, 754, 759, 766, 771, 776, 781, 786]
    need([int(r[0]) for r in rows] == path and sorted(used) == path,
         "instruction references")
    index = 749
    for name, here, width, op in rows:
        need(name == here and int(here) == index and int(width) == instruction_width(index), name)
        need(op.startswith("(W 0) ") and "Jump" not in op and "Call" not in op,
             f"non-branch {index}")
        index += int(width)
    need(index == 791 and instruction_width(791) == 4, "complete block")
    driver = (rocq / "X64DriverRomCommit.v").read_text()
    need("drive numericExecute 237 y bits" in driver and "Extended G 229 8" in driver
         and f"U (pc v) = b + {start+791}" in driver, "driver composition")
    print(len(rows), "decoded rows,", len(path), "executed in the intended path", path)
    print("Source comparison only. proof_acceptance=false full_port_complete=false")


if __name__ == "__main__":
    check()
