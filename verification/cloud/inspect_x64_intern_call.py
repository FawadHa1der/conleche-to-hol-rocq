#!/usr/bin/env python3
"""Match the presize return through CALL intern_reserved_pins against the pinned ELF."""
import argparse
import json
from pathlib import Path
import re

from inspect_x64_check_mode import check_tables
from inspect_x64_pin_loop import SYMBOLS as PIN, source_pins
from inspect_x64_presize import CALL_LINE, RETURN as START, RETURN_CODE, STAGED, check as check_presize
from inspect_x64_setup_guard import require, sha

FIRST_LINE, LAST_LINE = CALL_LINE + 1, 49975
RETURN, INTERN = 0x1C25A6, 0x206DC8
SYMBOLS = {"ca_f_check_a": PIN["ca_f_check_a"], "ca_exhausted": PIN["ca_exhausted"],
           "ca_f_intern_reserved_pins": INTERN}
OPS = [(RETURN_CODE, "movq %rax, 16(%rsp)"), (bytes.fromhex("4983ee01"), "subq $1, %r14"),
       (bytes.fromhex("0f82"), "jb ca_exhausted"), (b"\xe8", "call ca_f_intern_reserved_pins")]
IMAGE_SHA = "65e14d90a5cf7f4ac507dcaa935df558ccece2eb5e66fcdc49453bf942b1a6dd"
ROCQ = Path(__file__).resolve().parents[2] / "rocq/X64InternCallBytes.v"


def staged_context(raw, inlined):
    source_pins(raw, inlined)  # Checks the exact check_a prefix through presize_tables.
    functions = [s for s in raw.decode("ascii").splitlines() if s.startswith("fn ")]
    caller = functions[174]
    prefix = "(seq (call (2) presize_tables ()) "
    require(caller.count(prefix) == 1 and caller.partition(prefix)[2].startswith(
        "(seq (call (2) intern_reserved_pins ()) (seq (call (2) builtin_prelude ()) "),
        "wrong check_a continuation")
    require(functions[830].startswith("fn intern_reserved_pins 0 5 "), "wrong callee")
    return functions[830]


def check_relocation(address):
    require(address + 8 <= START or address >= RETURN + len(RETURN_CODE),
            "relocation overlaps call sequence or return site")


def verify(image, lines, symbols):
    require(len(image) == RETURN - START and symbols == SYMBOLS, "wrong call extent or symbols")
    require(lines == [*(s for _, s in OPS), OPS[0][1]], "wrong assembly through return site")
    cursor, rows = 0, []
    for line, (prefix, source) in enumerate(OPS, FIRST_LINE):
        at = cursor
        require(image.startswith(prefix, at), f"wrong opcode or operand at +{at}")
        cursor += len(prefix)
        row = {"image_offset": at, "source_line": line, "assembly": source}
        if source.startswith(("jb ", "call ")):
            label = source.split()[1]
            disp = int.from_bytes(image[cursor:cursor+4], "little", signed=True)
            cursor += 4
            target = START + cursor + disp
            require(target == symbols[label], f"wrong signed rel32 target for {label}")
            row.update(displacement=disp, target_label=label, target_virtual_address=target)
        row.update(bytes_hex=image[at:cursor].hex(), next_image_offset=cursor)
        rows.append(row)
    require(cursor == len(image) and sha(image) == IMAGE_SHA, "wrong intern call bytes")
    return rows


def check_rocq(source, image):
    lists = re.findall(r"^Definition internCallBytes : list Z :=\s*\[([\d;\s]+)\]\.", source, re.M)
    require(len(lists) == 1 and bytes(map(int, lists[0].split(";"))) == image,
            "wrong Rocq internCallBytes")
    require(f"Definition internPC b := W (b + {INTERN})." in source, "wrong Rocq internPC")


def check(elf, assembly):
    prior = check_presize(elf, assembly)
    binary, source = elf.read_bytes(), assembly.read_bytes()
    require(sha(binary) == prior["elf_sha256"] and sha(source) == prior["assembly_sha256"]
            and prior["return_address_from_stack"] == START, "wrong presize predecessor")
    count = prior["dynamic_relocations_inspected"]
    symbols = check_tables(binary, count, symbols=SYMBOLS, relocation=check_relocation)
    mapping = prior["load_mapping"]
    base = mapping["virtual_address"]
    require(all(base <= a < base + mapping["file_size"]
                for a in [*symbols.values(), START, RETURN + len(RETURN_CODE) - 1]),
            "call sequence or target outside executable PT_LOAD")
    pos = mapping["file_offset"] + START - base
    require(pos == 0x1C1592, "wrong intern call file offset")
    image = binary[pos:pos + RETURN - START]
    lines = source.decode("ascii").splitlines()
    rows = verify(image, lines[FIRST_LINE-1:LAST_LINE+1], symbols)
    require(lines[111681-1] == "ca_f_intern_reserved_pins:" and
            binary.startswith(RETURN_CODE, pos + len(image)), "wrong callee label or return site")
    bodies = []
    for name in ("checker.prog", "checker-inlined.prog"):
        raw = (assembly.parent / "staged" / name).read_bytes()
        require(sha(raw) == STAGED[name], "staged program changed")
        bodies.append(staged_context(raw, name == "checker-inlined.prog"))
    require(bodies[0] == bodies[1], "callee changed during inlining")
    rocq = ROCQ.read_bytes()
    check_rocq(rocq.decode(), image)
    return {
        "scope": "Finite comparison through CALL, before the first intern_reserved_pins fetch.",
        "proof_acceptance": False, "full_port_complete": False,
        "elf_sha256": sha(binary), "assembly_sha256": sha(source), "staged_sha256": STAGED,
        "extractor_sha256": sha(Path(__file__).read_bytes()), "rocq_source_sha256": sha(rocq),
        "caller_index": 174, "callee_index": 830, "callee_sha256": sha(bodies[0].encode()),
        "symbols": symbols, "load_mapping": mapping, "image_file_offset": pos,
        "image_virtual_start": START, "image_virtual_end_exclusive": RETURN,
        "image_bytes": len(image), "image_hex": image.hex(), "image_sha256": sha(image),
        "dynamic_relocations_inspected": count, "dynamic_relocations_in_image": 0,
        "instructions": rows, "return_address": RETURN, "return_site_hex": RETURN_CODE.hex(),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elf", type=Path, required=True)
    parser.add_argument("--assembly", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(check(args.elf, args.assembly), indent=2))
