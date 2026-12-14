#!/usr/bin/env python3
"""Extract the successful mode-3 path in the pinned ca_f_check dispatcher.

Account for all 139 bytes and every assembly label, including the skipped
blocks, so that local targets can be checked without an assembler. Report
the two discontiguous byte strings needed by the mode-3 execution proof.
"""
import argparse
import json
from pathlib import Path
import struct

from inspect_x64_enter import SYMBOLS as ENTRY_SYMBOLS, check as check_enter
from inspect_x64_setup_guard import require, sha

CHECK = ENTRY_SYMBOLS["ca_f_check"]
CHECK_A = 0x1C24B7
FILE_OFFSET = 0x1C142C
FUNCTION_SHA = "db796a13321f1a0d2fd63f2eb2003522c59395cd907f352f79cf41277594471f"
SYMBOLS = {
    "ca_f_check": CHECK, "ca_f_check_a": CHECK_A, "ca_f_check_b": 0x1C2CAE,
    "ca_exhausted": ENTRY_SYMBOLS["ca_exhausted"], "ca_error": 0x1AE8DB,
}

# (byte offset, opcode or complete non-branch encoding, checker.s line).
# Local .L labels need not survive as ELF symbols. They occupy zero bytes.
LAYOUT = [
    (0, "", "ca_f_check:"),
    (0, "4889e0", "movq %rsp, %rax"),
    (3, "492b4708", "subq 8(%r15), %rax"),
    (7, "4883f810", "cmpq $16, %rax"),
    (11, "0f82", "jb ca_exhausted"),
    (17, "4883ec08", "subq $8, %rsp"),
    (21, "4983bfe0a7000001", "cmpq $1, 42976(%r15)"),
    (29, "75", "jne .Lca_check_1E"),
    (31, "48c7c701000000", "movq $1, %rdi"),
    (38, "4983ee01", "subq $1, %r14"),
    (42, "0f82", "jb ca_exhausted"),
    (48, "4883c408", "addq $8, %rsp"),
    (52, "eb", "jmp ca_f_check_a"),
    (54, "eb", "jmp .Lca_check_1X"),
    (56, "", ".Lca_check_1E:"),
    (56, "", ".Lca_check_1X:"),
    (56, "4983bfe0a7000003", "cmpq $3, 42976(%r15)"),
    (64, "75", "jne .Lca_check_21E"),
    (66, "48c7c700000000", "movq $0, %rdi"),
    (73, "4983ee01", "subq $1, %r14"),
    (77, "0f82", "jb ca_exhausted"),
    (83, "4883c408", "addq $8, %rsp"),
    (87, "eb", "jmp ca_f_check_a"),
    (89, "eb", "jmp .Lca_check_21X"),
    (91, "", ".Lca_check_21E:"),
    (91, "", ".Lca_check_21X:"),
    (91, "4983bfe0a7000002", "cmpq $2, 42976(%r15)"),
    (99, "75", "jne .Lca_check_221E"),
    (101, "4983ee01", "subq $1, %r14"),
    (105, "0f82", "jb ca_exhausted"),
    (111, "4883c408", "addq $8, %rsp"),
    (115, "e9", "jmp ca_f_check_b"),
    (120, "eb", "jmp .Lca_check_221X"),
    (122, "", ".Lca_check_221E:"),
    (122, "", ".Lca_check_221X:"),
    (122, "e9", "jmp ca_error"),
    (127, "", ".Lca_check_0Z:"),
    (127, "48c7c000000000", "movq $0, %rax"),
    (134, "", ".Lca_check_0R:"),
    (134, "4883c408", "addq $8, %rsp"),
    (138, "c3", "ret"),
    (139, "", "ca_f_check_a:"),
]
TRANSFERS = {"0f82": ("jb", 4), "75": ("jne", 1), "eb": ("jmp", 1), "e9": ("jmp", 4)}
FIRST_LINE = 49887


def check_relocation(address):
    require(address + 8 <= CHECK or address >= CHECK_A, "relocation overlaps ca_f_check")


def check_tables(binary, expected_count, *, symbols=SYMBOLS, relocation=check_relocation):
    # check_enter already validates the ELF tables and restricts REL/RELA
    # to three eight-byte relocation kinds. Check this new range separately.
    shoff, = struct.unpack_from("<Q", binary, 40)
    shnum, = struct.unpack_from("<H", binary, 60)
    sections = [struct.unpack_from("<IIQQQQIIQQ", binary, shoff + i * 64)
                for i in range(shnum)]
    found, count = {}, 0
    for section in sections:
        kind, start, length, stride = section[1], section[4], section[5], section[9]
        if kind in (2, 11):
            strings = sections[section[6]]
            names = binary[strings[4]:strings[4] + strings[5]]
            for pos in range(start, start + length, stride):
                index, _, _, defined, value, _ = struct.unpack_from("<IBBHQQ", binary, pos)
                name = names[index:names.index(0, index)].decode("ascii")
                if name in symbols:
                    require(0 < defined < shnum and name not in found, "invalid checker symbol")
                    found[name] = value
        if kind in (4, 9):
            for pos in range(start, start + length, stride):
                relocation(struct.unpack_from("<Q", binary, pos)[0])
                count += 1
    require(found == symbols, "checker symbol or branch destination moved")
    require(count == expected_count, "relocation census mismatch")
    return found


def verify_function(image, lines, symbols):
    require(len(image) == CHECK_A - CHECK and len(lines) == len(LAYOUT), "wrong function extent")
    local = {line[:-1]: CHECK + at for at, opcode, line in LAYOUT
             if not opcode and line.startswith(".L")}
    targets = {**symbols, **local}
    rows, cursor = [], 0
    for index, (at, encoding, source) in enumerate(LAYOUT):
        require(at == cursor and lines[index] == source, f"wrong source at line {FIRST_LINE + index}")
        if not encoding:
            require(targets[source[:-1]] == CHECK + at, "misplaced label")
            continue
        opcode = bytes.fromhex(encoding)
        require(image.startswith(opcode, at), f"opcode or operand differs at +{at}")
        cursor += len(opcode)
        row = {"image_offset": at, "virtual_address": CHECK + at, "file_offset": FILE_OFFSET + at,
               "source_line": FIRST_LINE + index, "assembly": source}
        if encoding in TRANSFERS:
            mnemonic, width = TRANSFERS[encoding]
            verb, name = source.split()
            require(verb == mnemonic, "branch type mismatch")
            disp = int.from_bytes(image[cursor:cursor + width], "little", signed=True)
            cursor += width
            target = CHECK + cursor + disp
            require(target == targets[name], f"wrong signed target at +{at} for {name}")
            row.update(displacement=disp, target_label=name, target_virtual_address=target)
        row.update(next_image_offset=cursor, bytes_hex=image[at:cursor].hex())
        rows.append(row)
    require(cursor == len(image), "unconsumed function bytes")
    return rows, local


def mode3_path(rows):
    """Select a conditional path, with enough stack and fuel, using checked targets."""
    offsets = {row["image_offset"]: row for row in rows}
    path, seen, at = [], set(), 0
    while CHECK + at != CHECK_A:
        require(at in offsets and at not in seen, "path escaped or repeated an instruction")
        seen.add(at)
        row = offsets[at].copy()
        following = row["next_image_offset"]
        if "target_label" in row:
            verb = row["assembly"].split()[0]
            if verb == "jne":
                comparison = bytes.fromhex(path[-1]["bytes_hex"])
                require(comparison[:-1] == bytes.fromhex("4983bfe0a70000"), "not a mode comparison")
                taken = comparison[-1] != 3
            elif verb == "jb":
                require(at in (11, 77), "unexpected resource guard")
                taken = False
            else:
                require(verb == "jmp", "unknown control transfer")
                taken = True
            row["taken"] = taken
            if taken:
                following = row["target_virtual_address"] - CHECK
        row["path_successor_va"] = CHECK + following
        path.append(row)
        at = following
    require([row["image_offset"] for row in path] ==
            [0, 3, 7, 11, 17, 21, 29, 56, 64, 66, 73, 77, 83, 87], "unexpected mode-3 path")
    return path


def check(elf, assembly):
    entry = check_enter(elf, assembly)
    binary, asm = elf.read_bytes(), assembly.read_bytes()
    require(sha(binary) == entry["elf_sha256"] and sha(asm) == entry["assembly_sha256"],
            "artifact changed during inspection")
    symbols = check_tables(binary, entry["dynamic_relocations_inspected"])
    require(entry["instructions"][-1]["target_virtual_address"] == CHECK, "wrong incoming CALL")
    mapping = entry["load_mapping"]
    base = mapping["virtual_address"]
    require(all(base <= x < base + mapping["file_size"] for x in symbols.values()),
            "checker or branch target outside executable PT_LOAD")
    pos = mapping["file_offset"] + CHECK - base
    require(pos == FILE_OFFSET, "checker file offset changed")
    image = binary[pos:pos + CHECK_A - CHECK]
    start = FIRST_LINE - 1
    lines = asm.decode("ascii").splitlines()[start:start + len(LAYOUT)]
    rows, labels = verify_function(image, lines, symbols)
    require(sha(image) == FUNCTION_SHA, "dispatcher image digest changed")
    path = mode3_path(rows)
    slices = []
    for left, right in ((0, 31), (56, 89)):
        code = image[left:right]
        slices.append({"offset": left, "end_exclusive": right, "virtual_address": CHECK + left,
                       "file_offset": pos + left, "size": len(code), "sha256": sha(code),
                       "bytes_hex": code.hex(), "decimal_bytes": list(code)})
    require("".join(s["bytes_hex"] for s in slices) == "".join(r["bytes_hex"] for r in path),
            "path bytes and discontiguous slices disagree")
    return {
        "scope": "Finite artifact comparison, ending before the first ca_f_check_a fetch.",
        "proof_acceptance": False, "full_port_complete": False,
        "elf_sha256": sha(binary), "assembly_sha256": sha(asm),
        "extractor_sha256": sha(Path(__file__).read_bytes()),
        "load_mapping": mapping, "symbols": symbols, "local_labels": labels,
        "image_file_offset": pos, "image_virtual_start": CHECK,
        "image_virtual_end_exclusive": CHECK_A, "image_bytes": len(image),
        "image_sha256": sha(image), "image_hex": image.hex(),
        "source_first_line_one_based": FIRST_LINE,
        "source_end_label_line_one_based": FIRST_LINE + len(LAYOUT) - 1,
        "dynamic_relocations_inspected": entry["dynamic_relocations_inspected"],
        "dynamic_relocations_in_image": 0, "instructions": rows,
        "path_conditions": ["readable qwords at R15+8 and R15+42976",
                            "RSP at least 16 bytes above the stack limit at R15+8",
                            "mode word at R15+42976 equals 3", "R14 is nonzero"],
        "mode3_instruction_count": len(path), "mode3_path": path, "mode3_slices": slices,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elf", type=Path, required=True)
    parser.add_argument("--assembly", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(check(args.elf, args.assembly), indent=2))
