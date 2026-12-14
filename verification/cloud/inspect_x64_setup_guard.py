#!/usr/bin/env python3
"""Check the seven ca_setup guard instructions against the pinned ELF and Rocq literals."""
import argparse
import json
from pathlib import Path
import re
import struct

from inspect_x64_decline_image import inspect, require, sha

ROCQ = Path(__file__).resolve().parents[2] / "rocq"
START, END, DECLINE = 0x1990EA, 0x199111, 0x1AE883
GUARD_SHA = "48d4e580135e0ea35a635b131c933c700e5e7e73771a228f8cd9d692c2c7d374"


def check_tables(binary, info):
    # inspect() already validates the ELF64 section, string and entry bounds.
    shoff, = struct.unpack_from("<Q", binary, 40)
    shnum, = struct.unpack_from("<H", binary, 60)
    sections = [struct.unpack_from("<IIQQQQIIQQ", binary, shoff + i * 64)
                for i in range(shnum)]
    symbols = {}
    count = 0
    for section in sections:
        typ, start, length, stride = section[1], section[4], section[5], section[9]
        require(typ != 19, "packed RELR relocations not supported")
        if typ in (2, 11):
            strings = sections[section[6]]
            names = binary[strings[4]:strings[4] + strings[5]]
            for pos in range(start, start + length, stride):
                index, _, _, defined, value, _ = struct.unpack_from("<IBBHQQ", binary, pos)
                name = names[index:names.index(0, index)].decode("ascii")
                if name in ("ca_setup", "ca_abi_decline"):
                    require(0 < defined < shnum and name not in symbols, "bad setup symbol")
                    symbols[name] = value
        if typ in (4, 9):
            for pos in range(start, start + length, stride):
                address, reloc = struct.unpack_from("<QQ", binary, pos)
                # Each of GLOB_DAT, JUMP_SLOT and RELATIVE writes a full word.
                require((reloc & 0xffffffff) in (6, 7, 8), "unexpected relocation width")
                require(address + 8 <= START or address >= END, "relocation overlaps guard")
                count += 1
    require(count == info["dynamic_relocations_inspected"], "relocation count mismatch")
    require(symbols == {"ca_setup": START, "ca_abi_decline": DECLINE}, "setup symbols moved")
    return symbols, count


def check(elf, assembly):
    binary, asm = elf.read_bytes(), assembly.read_bytes()
    driver, _, info = inspect(binary, asm)
    symbols, relocations = check_tables(binary, info)
    mapping = info["load_mapping"]
    relative = START - mapping["virtual_address"]
    require(0 <= relative and DECLINE - mapping["virtual_address"] < mapping["file_size"],
            "guard or decline target outside file-backed RX PT_LOAD")
    offset = mapping["file_offset"] + relative
    code = binary[offset:offset + END - START]
    require(offset == 0x1980EA and sha(code) == GUARD_SHA, "guard offset or digest changed")

    source = (ROCQ / "X64SetupGuardBytes.v").read_bytes()
    text = source.decode("utf-8")
    body = re.search(r"^Definition guardBytes : list Z := \[([\d;\s]+)\]\.", text, re.M)
    require(body and bytes(int(x) for x in body[1].split(";")) == code,
            "Rocq guard literal differs from ELF")
    distance = START - info["image_virtual_start"]
    require(f"Definition guardPC b i := imagePC (b + {distance}) i." in text and
            f"Definition declinePC b := W (b + {DECLINE})." in text,
            "Rocq guard or decline address differs")
    require(f"Definition setupPC b := W (b + {START})." in
            (ROCQ / "X64DriverModeBytes.v").read_text(), "mode transfer address differs")
    allocation, = struct.unpack_from("<Q", code, 2)
    require(allocation == struct.unpack_from("<Q", driver, 17)[0] == 6253472382976,
            "guard allocation differs from entry")
    lines = asm.decode("ascii").splitlines()
    first = lines.index("ca_setup:")
    expected = [
        (0, 10, "48b8", "movq $6253472382976, %rax"),
        (10, 13, "4939c1", "cmpq %rax, %r9"),
        (13, 19, "0f82", "jb ca_abi_decline"),
        (19, 23, "4883fe00", "cmpq $0, %rsi"),
        (23, 29, "0f8c", "jl ca_abi_decline"),
        (29, 33, "4883f900", "cmpq $0, %rcx"),
        (33, 39, "0f8c", "jl ca_abi_decline"),
    ]
    rows = []
    for i, (at, after, opcode, statement) in enumerate(expected, 1):
        raw = code[at:after]
        require(raw.startswith(bytes.fromhex(opcode)) and lines[first + i] == statement,
                f"wrong opcode or assembly at guard offset {at}")
        row = {"image_offset": at, "next_image_offset": after, "bytes_hex": raw.hex(),
               "assembly": statement, "virtual_address": START + at, "file_offset": offset + at}
        if opcode in ("0f82", "0f8c"):
            delta, = struct.unpack("<i", raw[2:])
            target = START + after + delta
            require(target == symbols["ca_abi_decline"], "incorrect signed guard displacement")
            row.update(displacement=delta, target_virtual_address=target)
        rows.append(row)
    require(lines[first + 8] == "movq $35433480192, %rax", "unexpected store prefix")
    return {
        "scope": "ca_setup guard bytes only. ELF loading and hardware remain external.",
        "proof_acceptance": False, "full_port_complete": False,
        "elf_sha256": info["elf_sha256"], "assembly_sha256": info["assembly_sha256"],
        "rocq_source_sha256": sha(source), "extractor_sha256": sha(Path(__file__).read_bytes()),
        "symbols": symbols, "load_mapping": mapping, "image_virtual_start": START,
        "image_virtual_end_exclusive": END, "image_file_offset": offset,
        "image_bytes": len(code), "image_sha256": sha(code), "allocation": allocation,
        "source_first_line_one_based": first + 1, "source_last_line_one_based": first + 8,
        "dynamic_relocations_inspected": relocations, "dynamic_relocations_in_image": 0,
        "instructions": rows,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elf", type=Path, required=True)
    parser.add_argument("--assembly", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(check(args.elf, args.assembly), indent=2))
