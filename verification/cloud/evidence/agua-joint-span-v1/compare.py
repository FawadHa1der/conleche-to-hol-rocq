"""Check the span block against the pinned checker PIE. No proof credit."""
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
    need(instruction_width(273) == 6 and text[offset+273:offset+279] == bytes.fromhex("0f8540020000")
         and "wr_pc : pc v = romNameOffset b 279;" in (rocq / "X64RomWordSteps.v").read_text(),
         "previous JNE and saved PC")
    src = (rocq / "X64RomSpanBytes.v").read_text()
    need("Definition span := MkBlock 279 spanBytes." in src, "block start")
    data, = re.findall(r"Definition spanBytes : list Z := \[([\s\d;]+)\]\.", src)
    literal = bytes(map(int, data.split(";")))
    need(len(literal) == 133 and literal == text[offset+279:offset+412], "spanBytes")
    print("spanBytes", start+279, len(literal), sha256(literal).hexdigest())
    rows = re.findall(r"^Lemma op_(\d+) b : BlockRow span b (\d+) (\d+) (.+)\.$", src, re.M)
    steps = (rocq / "X64RomSpanSteps.v").read_text()
    used = [int(i) for i in re.findall(r"\(op_(\d+) b\)", steps)]
    skipped = {339, 344}
    need(len(rows) == 28 and len(used) == 26
         and used == [int(r[0]) for r in rows if int(r[0]) not in skipped], "executed rows")
    # Validate skipped transfers too. The taken JAE jumps directly to +349.
    transfers = {
        320: ("77", "JumpIf CA", start+339),
        337: ("73", "JumpIf CAE", start+349),
        339: ("e9", "Jump", error),
        344: ("e9", "Jump", start+776),
        379: ("0f87", "JumpIf CA", error),
        395: ("0f87", "JumpIf CA", error),
        410: ("73", "JumpIf CAE", start+443),
    }
    destinations = {}
    index = 279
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
    need(index == 412 and destinations.keys() == transfers.keys(), "complete block")
    instruction_width(index)
    driver = (rocq / "X64DriverRomSpan.v").read_text()
    need("drive numericExecute 150 y bits" in driver and "Extended G 124 26" in driver
         and f"U (pc v) = b + {start+412}" in driver, "driver composition")
    print(len(rows), "decoded rows,", len(used), "executed, transfer targets", destinations)
    print("Source comparison only. proof_acceptance=false full_port_complete=false")


if __name__ == "__main__":
    check()
