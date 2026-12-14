#!/usr/bin/env python3
"""Compare the entry of intern_reserved_pins through its first CALL to rom_names_to."""
import argparse
import json
from pathlib import Path
import re
import struct

from inspect_x64_cap_body import STAGED, table_positions
from inspect_x64_check_mode import SYMBOLS as MODE, check_tables
from inspect_x64_intern_call import INTERN, check as check_caller
from inspect_x64_setup_guard import require, sha
from inspect_x64_setup_stores import END as STORES, SLOT, TAIL, encoding

FIRST_LINE, LAST_LINE = 111682, 111694
RETURN, ROM_NAMES = 0x206E0F, 0x253134
RETURN_CODE = bytes.fromhex("48890424")
SYMBOLS = {"ca_f_intern_reserved_pins": INTERN, "ca_f_rom_names_to": ROM_NAMES,
           "ca_exhausted": MODE["ca_exhausted"], "ca_error": MODE["ca_error"]}
IMAGE_SHA = "cdbf672496fae72bbe65846dfe3edbbfa196baf327a4a31f401659a593918021"
ROCQ = Path(__file__).resolve().parents[2] / "rocq/X64InternEntryBytes.v"
ARRAY, MIN_WORDS, ARGS = 128, 71, (0, 51, 1)


def declarations(raw):
    functions = [s for s in raw.decode("ascii").splitlines() if s.startswith("fn ")]
    args = " ".join(f"(c {x})" for x in ARGS)
    prefix = (f"fn intern_reserved_pins 0 5 (seq (if (cmp ult (n64 {ARRAY}) (c {MIN_WORDS})) "
              f"abort skip) (seq (call (0) rom_names_to ({args})) "
              "(seq (call (0) rom_names_to ((v 0) (c 16) (c 55))) ")
    require(len(functions) == 1819 and functions[830].startswith(prefix), "wrong reserved entry")
    require(functions[1457].startswith("fn rom_names_to 3 5 "), "wrong rom_names_to signature")
    return functions[830], functions[1457]


def descriptor(table):
    position = table_positions(table)[ARRAY, False]
    base = 16 + 8 * position
    length = base + 8 * (table["nb"] + table["nw"])
    require((position, base, length) == (138, 1120, 2584), "wrong reserved array descriptor")
    return position, base, length


def read_staged(staged):
    blobs = {name: (staged / name).read_bytes() for name in STAGED}
    require({name: sha(raw) for name, raw in blobs.items()} == STAGED, "staged export changed")
    caller, target = declarations(blobs["checker.prog"])
    require((caller, target) == declarations(blobs["checker-inlined.prog"]),
            "inlining changed the reserved or ROM function")
    return descriptor(json.loads(blobs["checker-table.json"])), sha(target.encode())


def setup(image, lines, fields):
    # The live descriptor length installed by ca_setup is distinct from the guard threshold.
    position, base, length = fields
    for disp, kind, value in [(base, "addr", SLOT * position), (length, "imm", 1 << 32)]:
        steps = encoding(disp, kind, value)[1]
        last = steps[-1][0]
        require(lines.count(last) == 1, f"missing setup store at {disp}")
        end = lines.index(last) + 1
        require(lines[end-len(steps):end] == [s for s, _ in steps] and
                image.count(b"".join(code for _, code in steps)) == 1, f"wrong setup at {disp}")


def operations(length):
    yield "4889e0", "movq %rsp, %rax"
    yield "492b4708", "subq 8(%r15), %rax"
    yield "4883f830", "cmpq $48, %rax"
    yield "0f82", "jb ca_exhausted"
    yield "4883ec28", "subq $40, %rsp"
    yield "4983bf" + struct.pack("<ib", length, MIN_WORDS).hex(), f"cmpq ${MIN_WORDS}, {length}(%r15)"
    yield "0f82", "jb ca_error"
    for (op, reg), arg in zip([("48c7c7", "rdi"), ("49c7c0", "r8"), ("49c7c1", "r9")], ARGS, strict=True):
        yield op + struct.pack("<i", arg).hex(), f"movq ${arg}, %{reg}"
    yield "4983ee01", "subq $1, %r14"
    yield "0f82", "jb ca_exhausted"
    yield "e8", "call ca_f_rom_names_to"


def verify(image, lines, symbols, length):
    require(symbols == SYMBOLS and len(image) == RETURN - INTERN, "wrong symbols or entry extent")
    ops = list(operations(length))
    require(lines == ["ca_f_intern_reserved_pins:", *(s for _, s in ops), "movq %rax, (%rsp)"],
            "wrong reserved entry assembly")
    rows, cursor = [], 0
    for line, (opcode, source) in enumerate(ops, FIRST_LINE):
        at, code = cursor, bytes.fromhex(opcode)
        require(image.startswith(code, at), f"wrong opcode or operand at +{at}")
        cursor += len(code)
        row = {"source_line": line, "image_offset": at, "assembly": source}
        if opcode in ("0f82", "e8"):
            label = source.split()[1]
            disp, = struct.unpack_from("<i", image, cursor)
            cursor += 4
            target = INTERN + cursor + disp
            require(target == symbols[label], f"wrong signed target at +{at}")
            row.update(displacement=disp, target_label=label, target_virtual_address=target)
        row.update(bytes_hex=image[at:cursor].hex(), next_image_offset=cursor)
        rows.append(row)
    require(cursor == len(image) and sha(image) == IMAGE_SHA, "wrong entry bytes")
    return rows


def check_relocation(address):
    require(address + 8 <= INTERN or address >= RETURN + len(RETURN_CODE),
            "relocation overlaps reserved entry or return site")


def check_rocq(source, image):
    matches = re.findall(r"^Definition internEntryBytes : list Z :=\s*\[([\d;\s]+)\]\.", source, re.M)
    require(len(matches) == 1 and bytes(map(int, matches[0].split(";"))) == image,
            "wrong Rocq internEntryBytes")
    require(f"Definition romNamesPC b := W (b + {ROM_NAMES})." in source, "wrong Rocq romNamesPC")


def check(elf, assembly):
    prior = check_caller(elf, assembly)
    binary, source = elf.read_bytes(), assembly.read_bytes()
    require(sha(binary) == prior["elf_sha256"] and sha(source) == prior["assembly_sha256"]
            and prior["instructions"][-1]["target_virtual_address"] == INTERN, "wrong intern caller")
    count = prior["dynamic_relocations_inspected"]
    symbols = check_tables(binary, count, symbols=SYMBOLS, relocation=check_relocation)
    mapping = prior["load_mapping"]
    base = mapping["virtual_address"]
    require(all(base <= a < base + mapping["file_size"]
                for a in [*symbols.values(), RETURN + len(RETURN_CODE) - 1, STORES]),
            "entry or target outside executable PT_LOAD")
    delta = mapping["file_offset"] - base
    require(delta + INTERN == 0x205DC8, "wrong file offset")
    fields, callee_sha = read_staged(assembly.parent / "staged")
    lines = source.decode("ascii").splitlines()
    setup(binary[delta + STORES:delta + TAIL],
          lines[lines.index("ca_setup:"):lines.index("ca_abi_decline:")], fields)
    image = binary[delta + INTERN:delta + RETURN]
    rows = verify(image, lines[FIRST_LINE-2:LAST_LINE+1], symbols, fields[2])
    require(lines[181234-1] == "ca_f_rom_names_to:" and binary.startswith(RETURN_CODE, delta + RETURN),
            "wrong rom_names_to label or return site")
    rocq = ROCQ.read_bytes()
    check_rocq(rocq.decode(), image)
    return {
        "scope": "Finite comparison through CALL, before the first rom_names_to fetch.",
        "proof_acceptance": False, "full_port_complete": False,
        "elf_sha256": sha(binary), "assembly_sha256": sha(source), "staged_sha256": STAGED,
        "extractor_sha256": sha(Path(__file__).read_bytes()), "rocq_source_sha256": sha(rocq),
        "caller_index": 830, "callee_index": 1457, "callee_sha256": callee_sha,
        "symbols": symbols, "load_mapping": mapping, "image_file_offset": delta + INTERN,
        "image_virtual_start": INTERN, "image_virtual_end_exclusive": RETURN,
        "image_bytes": len(image), "image_hex": image.hex(), "image_sha256": sha(image),
        "dynamic_relocations_inspected": count, "dynamic_relocations_in_image": 0,
        "array": ARRAY, "position": fields[0], "base_disp": fields[1], "length_disp": fields[2],
        "setup_words": 1 << 32, "minimum_words": MIN_WORDS, "arguments": list(ARGS),
        "instructions": rows, "return_address": RETURN, "return_site_hex": RETURN_CODE.hex(),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elf", type=Path, required=True)
    parser.add_argument("--assembly", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(check(args.elf, args.assembly), indent=2))
