#!/usr/bin/env python3
"""Compare the nine instructions through CALL ca_f_cap_check to the pinned ELF."""
import argparse
import json
from pathlib import Path

from inspect_x64_check_mode import CHECK_A, SYMBOLS as MODE, check as check_mode, check_tables
from inspect_x64_setup_guard import require, sha

RETURN = CHECK_A + 42
CAP = 0x1BDB7F
SYMBOLS = {"ca_f_check_a": CHECK_A, "ca_f_cap_check": CAP, "ca_exhausted": MODE["ca_exhausted"]}
IMAGE_SHA = "2b4bf9437116f39d7ab20cc5d87928c0513f7f692717b06ae4da6fcb3dc4763e"
FIRST_LINE = 49928
OPS = [
    ("4889e0", "movq %rsp, %rax"),
    ("492b4708", "subq 8(%r15), %rax"),
    ("483d80000000", "cmpq $128, %rax"),
    ("0f82", "jb ca_exhausted"),
    ("4883ec38", "subq $56, %rsp"),
    ("48893c24", "movq %rdi, (%rsp)"),
    ("4983ee01", "subq $1, %r14"),
    ("0f82", "jb ca_exhausted"),
    ("e8", "call ca_f_cap_check"),
]


def check_relocation(address):
    require(address + 8 <= CHECK_A or address >= RETURN, "relocation overlaps check_a prologue")


def verify(image, lines, symbols):
    require(symbols["ca_f_check_a"] == CHECK_A and len(image) == RETURN - CHECK_A, "wrong image")
    require(lines == ["ca_f_check_a:", *(s for _, s in OPS), "movq %rax, 16(%rsp)"],
            "unexpected assembly through return address")
    rows = []
    cursor = 0
    for i, (opcode, source) in enumerate(OPS, 1):
        at = cursor
        prefix = bytes.fromhex(opcode)
        require(image.startswith(prefix, at), f"wrong instruction at +{at}")
        cursor += len(prefix)
        row = {"image_offset": at, "virtual_address": CHECK_A + at,
               "source_line": FIRST_LINE + i, "assembly": source}
        if opcode in ("0f82", "e8"):
            displacement = int.from_bytes(image[cursor:cursor+4], "little", signed=True)
            cursor += 4
            target = CHECK_A + cursor + displacement
            name = source.split()[1]
            require(target == symbols[name], f"wrong signed rel32 target for {name}")
            row.update(displacement=displacement, target_label=name, target_virtual_address=target)
        row.update(bytes_hex=image[at:cursor].hex(), next_image_offset=cursor)
        rows.append(row)
    require(cursor == len(image), "wrong return address")
    return rows


def check(elf, assembly):
    mode = check_mode(elf, assembly)
    binary, source = elf.read_bytes(), assembly.read_bytes()
    require(sha(binary) == mode["elf_sha256"] and sha(source) == mode["assembly_sha256"],
            "artifact changed during inspection")
    require(mode["mode3_path"][-1]["path_successor_va"] == CHECK_A, "wrong mode-3 exit")
    count = mode["dynamic_relocations_inspected"]
    symbols = check_tables(binary, count, symbols=SYMBOLS, relocation=check_relocation)
    mapping = mode["load_mapping"]
    base = mapping["virtual_address"]
    require(all(base <= a < base + mapping["file_size"] for a in [*symbols.values(), RETURN]),
            "instruction or target outside executable PT_LOAD")
    pos = mapping["file_offset"] + CHECK_A - base
    require(pos == 0x1C14B7, "unexpected file offset")
    image = binary[pos:pos + RETURN - CHECK_A]
    lines = source.decode("ascii").splitlines()
    rows = verify(image, lines[FIRST_LINE-1:FIRST_LINE + len(OPS) + 1], symbols)
    require(sha(image) == IMAGE_SHA, "wrong image hash")
    return {"scope": "Finite artifact comparison through CALL, before the first cap_check fetch.",
            "proof_acceptance": False, "full_port_complete": False, "elf_sha256": sha(binary),
            "assembly_sha256": sha(source), "extractor_sha256": sha(Path(__file__).read_bytes()),
            "load_mapping": mapping, "symbols": symbols, "image_file_offset": pos,
            "image_virtual_start": CHECK_A, "return_address": RETURN,
            "image_sha256": sha(image), "image_hex": image.hex(), "decimal_bytes": list(image),
            "dynamic_relocations_inspected": count, "dynamic_relocations_in_image": 0,
            "instructions": rows}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elf", type=Path, required=True)
    parser.add_argument("--assembly", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(check(args.elf, args.assembly), indent=2))
