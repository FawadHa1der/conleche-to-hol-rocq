#!/usr/bin/env python3
"""Check ca_enter through the direct call to ca_f_check in the pinned ELF.

The 51-byte prologue and the 11-byte fuel/call sequence have independent
Rocq literals. Check both against the ELF, source assembly, symbol table and
relocation ranges without executing the binary or a proof tool.
"""
import argparse
import json
from pathlib import Path
import re
import struct

from inspect_x64_decline_image import inspect, require, sha
from inspect_x64_setup_guard import check_tables

ROCQ = Path(__file__).resolve().parents[2] / "rocq"
ENTER, BURN, AFTER = 0x1AE892, 0x1AE8C5, 0x1AE8D0
FILE_OFFSET = 0x1AD892
SYMBOLS = {"ca_enter": ENTER, "ca_exhausted": 0x1AE8D2, "ca_f_check": 0x1C242C}
IMAGE_SHA = "8ee44fb278c47af260e87dec4d627bfa442f44bb1a89a8916eaa245cc2d4a9b5"

# Offsets are relative to ca_enter. Decode the disp32 fields and both
# signed branches below, independently of the Rocq byte lists.
OPS = [
    (0, "4c89bf", "movq %r15, 43008(%rdi)"),
    (7, "48899f", "movq %rbx, 43016(%rdi)"),
    (14, "4c89a7", "movq %r12, 43024(%rdi)"),
    (21, "4c89af", "movq %r13, 43032(%rdi)"),
    (28, "55", "pushq %rbp"),
    (29, "4156", "pushq %r14"),
    (31, "57", "pushq %rdi"),
    (32, "4889e5", "movq %rsp, %rbp"),
    (35, "4989ff", "movq %rdi, %r15"),
    (38, "4989f6", "movq %rsi, %r14"),
    (41, "498b27", "movq (%r15), %rsp"),
    (44, "498db7", "lea 43008(%r15), %rsi"),
    (51, "4983ee01", "subq $1, %r14"),
    (55, "72", "jb ca_exhausted"),
    (57, "e8", "call ca_f_check"),
]
DISPLACEMENTS = {0: 43008, 7: 43016, 14: 43024, 21: 43032, 44: 43008}
BRANCHES = {55: ("ca_exhausted", 1), 57: ("ca_f_check", 4)}


def check_relocation(address):
    require(address + 8 <= ENTER or AFTER <= address, "relocation overlaps ca_enter")


def inspect_tables(binary, info):
    # Reuse the pinned reader's validation of ELF bounds, REL/RELA strides,
    # the relocation census and the writable width of each relocation.
    _, count = check_tables(binary, info)
    shoff, = struct.unpack_from("<Q", binary, 40)
    shnum, = struct.unpack_from("<H", binary, 60)
    sections = [struct.unpack_from("<IIQQQQIIQQ", binary, shoff + i * 64)
                for i in range(shnum)]
    found, checked = {}, 0
    for section in sections:
        kind, start, size, stride = section[1], section[4], section[5], section[9]
        if kind in (2, 11):
            strings = sections[section[6]]
            names = binary[strings[4]:strings[4] + strings[5]]
            for pos in range(start, start + size, stride):
                index, _, _, defined, value, _ = struct.unpack_from("<IBBHQQ", binary, pos)
                name = names[index:names.index(0, index)].decode("ascii")
                if name in SYMBOLS:
                    require(0 < defined < shnum and name not in found, "bad entry symbol")
                    found[name] = value
        if kind in (4, 9):
            for pos in range(start, start + size, stride):
                check_relocation(struct.unpack_from("<Q", binary, pos)[0])
                checked += 1
    require(found == SYMBOLS, "entry or control transfer symbol moved")
    require(checked == count, "entry relocation census mismatch")
    return found, checked


def verify_instructions(image, lines, symbols):
    require(len(image) == AFTER - ENTER and len(lines) == len(OPS), "wrong entry extent")
    rows = []
    for i, (at, opcode, source) in enumerate(OPS):
        after = OPS[i + 1][0] if i + 1 < len(OPS) else len(image)
        raw, prefix = image[at:after], bytes.fromhex(opcode)
        require(lines[i] == source, f"unexpected assembly at ca_enter+{at}")
        require(raw.startswith(prefix), f"unexpected opcode at ca_enter+{at}")
        payload = raw[len(prefix):]
        row = {"image_offset": at, "next_image_offset": after,
               "virtual_address": ENTER + at, "file_offset": FILE_OFFSET + at,
               "assembly": source, "bytes_hex": raw.hex()}
        if at in DISPLACEMENTS:
            disp = int.from_bytes(payload, "little", signed=True)
            require(len(payload) == 4 and disp == DISPLACEMENTS[at], "wrong memory displacement")
            row["memory_displacement"] = disp
        elif at in BRANCHES:
            name, width = BRANCHES[at]
            disp = int.from_bytes(payload, "little", signed=True)
            target = ENTER + after + disp
            require(len(payload) == width and target == symbols[name], f"wrong target for {name}")
            row.update(displacement=disp, target_symbol=name, target_virtual_address=target)
        else:
            require(not payload, f"unexpected trailing bytes at ca_enter+{at}")
        rows.append(row)
    return rows


def verify_literals(image, tail, prologue, call):
    def literal(text, name, typed):
        tag = r"\s*:\s*list Z" if not typed else ""
        item = r"B\s+\d+" if typed else r"\d+"
        pattern = rf"^Definition {name}{tag}\s*:=\s*\[\s*({item}(?:\s*;\s*{item})*)\s*\]\."
        matches = re.findall(pattern, text, re.M)
        require(len(matches) == 1, f"missing or ambiguous literal {name}")
        return bytes(map(int, re.findall(r"\d+", matches[0])))

    require(literal(prologue, "prologueBytes", False) == image[:BURN - ENTER],
            "wrong Rocq prologue bytes")
    for name, start, end in (("subBytes", 51, 55), ("belowBytes", 55, 57), ("callBytes", 57, 62)):
        require(literal(call, name, True) == image[start:end], f"wrong Rocq {name}")
    for text, declaration in (
        (tail, f"enterPC b := W (b + {ENTER})"),
        (prologue, "prologuePC b i := offset (enterPC b) i"),
        (call, f"burnPC b := W (b + {BURN})"),
        (call, f"exhaustedPC b := W (b + {SYMBOLS['ca_exhausted']})"),
        (call, f"checkPC b := W (b + {SYMBOLS['ca_f_check']})"),
        (call, f"afterCall b := offset (burnPC b) {AFTER - BURN}"),
        (call, "checkerCallBytes := subBytes ++ belowBytes ++ callBytes"),
    ):
        require(f"Definition {declaration}." in text.splitlines(), f"wrong Rocq {declaration}")


def check(elf, assembly):
    binary, asm = elf.read_bytes(), assembly.read_bytes()
    _, _, info = inspect(binary, asm)
    symbols, count = inspect_tables(binary, info)
    mapping = info["load_mapping"]
    base = mapping["virtual_address"]
    require(base <= ENTER and max(symbols.values()) < base + mapping["file_size"],
            "entry or branch target outside file-backed executable segment")
    offset = mapping["file_offset"] + ENTER - base
    require(offset == FILE_OFFSET, "entry file offset changed")
    image = binary[offset:offset + AFTER - ENTER]
    lines = asm.decode("ascii").splitlines()
    first = lines.index("ca_enter:")
    last = first + len(OPS)
    require(first + 1 == 32808 and lines[last + 1:last + 3] == ["jmp ca_ok", "ca_exhausted:"],
            "wrong assembly boundaries")
    rows = verify_instructions(image, lines[first + 1:last + 1], symbols)
    require(sha(image) == IMAGE_SHA, "entry image changed")
    names = ("X64SetupTailBytes.v", "X64EnterPrologueBytes.v", "X64CheckerCallBytes.v")
    sources = {name: (ROCQ / name).read_bytes() for name in names}
    verify_literals(image, *(src.decode("utf-8") for src in sources.values()))
    return {
        "scope": "Finite ca_enter artifact comparison through CALL. Loading and hardware remain external.",
        "proof_acceptance": False, "full_port_complete": False,
        "elf_sha256": info["elf_sha256"], "assembly_sha256": info["assembly_sha256"],
        "extractor_sha256": sha(Path(__file__).read_bytes()),
        "rocq_sources": {name: sha(src) for name, src in sources.items()},
        "symbols": symbols, "load_mapping": mapping, "image_file_offset": offset,
        "image_virtual_start": ENTER, "image_virtual_end_exclusive": AFTER,
        "image_bytes": len(image), "image_sha256": sha(image),
        "prologue_bytes": BURN - ENTER, "prologue_sha256": sha(image[:BURN - ENTER]),
        "burn_virtual_address": BURN, "fuel_call_bytes": AFTER - BURN,
        "fuel_call_sha256": sha(image[BURN - ENTER:]), "return_virtual_address": AFTER,
        "source_first_line_one_based": first + 1, "source_last_line_one_based": last + 1,
        "dynamic_relocations_inspected": count, "dynamic_relocations_in_image": 0,
        "instructions": rows,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elf", type=Path, required=True)
    parser.add_argument("--assembly", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(check(args.elf, args.assembly), indent=2))
