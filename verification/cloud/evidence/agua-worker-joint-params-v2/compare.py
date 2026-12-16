"""Check both character reads and the scan loop against the pinned checker PIE."""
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
    need(instruction_width(410) == 2 and text[offset+410:offset+412] == bytes.fromhex("731f")
         and "sr_pc : pc v = romNameOffset b 412;" in (rocq / "X64RomSpanRun.v").read_text(),
         "previous JAE and saved PC")
    src = (rocq / "X64RomScanBytes.v").read_text()
    need("Definition scanBlock := MkBlock 412 scanBytes." in src, "block start")
    data, = re.findall(r"Definition scanBytes : list Z := \[([\s\d;]+)\]\.", src)
    literal = bytes(map(int, data.split(";")))
    need(len(literal) == 58 and literal == text[offset+412:offset+470], "scanBytes")
    print("scanBytes", start+412, len(literal), sha256(literal).hexdigest())
    rows = re.findall(r"^Lemma op_(\d+) b : BlockRow scanBlock b (\d+) (\d+) (.+)\.$", src, re.M)
    steps = (rocq / "X64RomScanSteps.v").read_text()
    used = [int(i) for i in re.findall(r"\(op_(\d+) b\)", steps)]
    loop = [412, 417, 426, 430, 432, 436, 441]
    spill = [443, 448, 453, 458]
    need(len(rows) == 13 and [int(r[0]) for r in rows] == loop+spill+[460, 465]
         and used == loop+spill and steps.count("(one_char b ") == 2, "two iterations and spill")
    transfers = {
        430: ("75", "JumpIf CNE", start+443),
        441: ("72", "JumpIf CB", start+412),
        458: ("74", "JumpIf CE", start+470),
        460: ("e9", "Jump", error),
        465: ("e9", "Jump", start+776),
    }
    destinations = {}
    index = 412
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
    need(index == 470 and destinations.keys() == transfers.keys(), "complete block")
    driver = (rocq / "X64DriverRomScan.v").read_text()
    need("drive numericExecute 168 y bits" in driver and "Extended G 150 18" in driver
         and f"U (pc v) = b + {start+470}" in driver, "driver composition")
    print(len(rows), "decoded rows,", 2*len(loop)+len(spill), "executed, transfer targets", destinations)

    # The ROM and input pins are generated source literals. The runtime
    # allocation and actual addresses are obligations in the Rocq modules.
    generated = Path("/workspace/.proof-native/linux-generated")
    def octets(file, symbol):
        code = (generated / file).read_text()
        pattern = rf"^Definition {symbol} : list byte := \[(.+)\]\.$"
        body, = re.findall(pattern, code, re.M)
        return bytes(int(cell.removeprefix("B ").removesuffix("%Z")) for cell in body.split(";"))

    pins = octets("AguaCheckerInlinedData.v", "AguaCheckerInlinedData0001")
    classes = octets("AguaCheckerInlinedData.v", "AguaCheckerInlinedData0009")
    rom = octets("AguaCheckerTable.v", "checkerRom")
    disp = int.from_bytes(text[offset+422:offset+426], "little", signed=True)
    first = disp - (16 + 24*(2+181))
    need(len(rom) == 38474 and len(pins) == 21375 and pins == rom[17099:], "ROM pin prefix")
    need(disp == 5039 and first == 631 and len(classes) == 256
         and classes == rom[first:first+256], "class slice")
    need(pins[10:12] == b"Eq" and all(classes[ch] == 0 for ch in pins[10:12]), "scan outcome")
    print("ROM offset", first, "character indices", list(pins[10:12]), "class bytes", [0, 0])
    print("Source comparison only. proof_acceptance=false full_port_complete=false")


if __name__ == "__main__":
    check()
