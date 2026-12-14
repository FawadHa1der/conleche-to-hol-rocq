#!/usr/bin/env python3
"""Check all rom_names_to wrapper bytes, including skipped blocks and the tail jump.

Count only wrapper instructions. The positive path stops at the rom_name
call and resumes at its return site for the second segment.
"""
import argparse
import json
from pathlib import Path
import re
import struct

from inspect_x64_cap_body import STAGED
from inspect_x64_check_mode import check_tables
from inspect_x64_intern_entry import ROM_NAMES as START, SYMBOLS as ENTRY, check as check_entry, operations
from inspect_x64_setup_guard import require, sha

FIRST_LINE, END_LINE = 181234, 181276
READER, END = 0x252D7B, 0x2531DA
SYMBOLS = {"ca_f_rom_name": READER, "ca_f_rom_names_to": START, "ca_f_rom_pin_sets": END,
           "ca_exhausted": ENTRY["ca_exhausted"], "ca_error": ENTRY["ca_error"]}
ROCQ = Path(__file__).resolve().parents[2] / "rocq/X64RomNamesBytes.v"
IMAGE_SHA = "e0b6d65d00b55f39b8357a420792176d2e63746c838345f522732da9595bab9c"
READER_SHA = {"checker.prog": "6de67c282a748518689a0871f59ec2618a844f7b0e9509e4593878006e198a1d",
              "checker-inlined.prog": "f97ecf8c529d3df855c558e1b9236879983efe60d3c558e270539589c2a003e7"}
TRANSFERS = {"0f82": 4, "75": 1, "eb": 1, "e8": 4, "0f83": 4, "e9": 4}


def declaration(raw, name):
    functions = [s for s in raw.splitlines() if s.startswith(b"fn ")]
    body = (b"fn rom_names_to 3 5 (seq (if (cmp eq (v 1) (c 0)) (ret (v 0)) skip) "
            b"(seq (call (3 0) rom_name ((v 0))) (seq (s64 128 (v 2) (v 3)) "
            b"(seq (call (4) rom_names_to ((v 0) (b sub (v 1) (c 1)) (b add (v 2) (c 1)))) "
            b"(ret (v 4))))))")
    require(len(functions) == 1819 and functions[1457] == body, "wrong traversal declaration")
    # Inlining changes the reader's locals and folds in rom_u64 and rom_put.
    require(sha(functions[1456]) == READER_SHA[name], "wrong rom_name binding")
    return sha(body)


def layout(base, length):
    yield "", "ca_f_rom_names_to:"
    yield from list(operations(length))[:5]  # same stack test and reservation as the caller
    yield from [
        ("48893c24", "movq %rdi, (%rsp)"),
        ("4c89442408", "movq %r8, 8(%rsp)"),
        ("4c894c2410", "movq %r9, 16(%rsp)"),
        ("48837c240800", "cmpq $0, 8(%rsp)"),
        ("75", "jne .Lca_rom_names_to_1E"),
        ("488b0424", "movq (%rsp), %rax"),
        ("eb", "jmp .Lca_rom_names_to_0R"),
        ("eb", "jmp .Lca_rom_names_to_1X"),
        ("", ".Lca_rom_names_to_1E:"),
        ("", ".Lca_rom_names_to_1X:"),
        ("488b3c24", "movq (%rsp), %rdi"),
        ("4983ee01", "subq $1, %r14"),
        ("0f82", "jb ca_exhausted"),
        ("e8", "call ca_f_rom_name"),
        ("4889442418", "movq %rax, 24(%rsp)"),
        ("48893c24", "movq %rdi, (%rsp)"),
        ("488b442418", "movq 24(%rsp), %rax"),
        ("488b4c2410", "movq 16(%rsp), %rcx"),
        ("493b8f" + struct.pack("<i", length).hex(), f"cmpq {length}(%r15), %rcx"),
        ("0f83", "jae ca_error"),
        ("498b97" + struct.pack("<i", base).hex(), f"movq {base}(%r15), %rdx"),
        ("488904ca", "movq %rax, (%rdx,%rcx,8)"),
        ("488b3c24", "movq (%rsp), %rdi"),
        ("4c8b442408", "movq 8(%rsp), %r8"),
        ("4983e801", "subq $1, %r8"),
        ("4c8b4c2410", "movq 16(%rsp), %r9"),
        ("4983c101", "addq $1, %r9"),
        ("4983ee01", "subq $1, %r14"),
        ("0f82", "jb ca_exhausted"),
        ("4883c428", "addq $40, %rsp"),
        ("e9", "jmp ca_f_rom_names_to"),
        ("", ".Lca_rom_names_to_0Z:"),
        ("48c7c000000000", "movq $0, %rax"),
        ("", ".Lca_rom_names_to_0R:"),
        ("4883c428", "addq $40, %rsp"),
        ("c3", "ret"),
        ("", "ca_f_rom_pin_sets:"),
    ]


def verify(image, lines, symbols, base, length):
    require(symbols == SYMBOLS and len(image) == END - START, "wrong traversal symbols or extent")
    plan = list(layout(base, length))
    require(lines == [s for _, s in plan], "wrong rom_names_to assembly")
    cursor, labels, rows = 0, {}, []
    for line, (opcode, source) in enumerate(plan, FIRST_LINE):
        if not opcode:
            labels[source[:-1]] = START + cursor
            continue
        at, raw = cursor, bytes.fromhex(opcode)
        require(image.startswith(raw, at), f"wrong opcode or operand at +{at}")
        cursor += len(raw)
        row = {"image_offset": at, "source_line": line, "assembly": source}
        if opcode in TRANSFERS:
            width = TRANSFERS[opcode]
            disp = int.from_bytes(image[cursor:cursor+width], "little", signed=True)
            cursor += width
            row.update(displacement=disp, target_label=source.split()[1],
                       target_virtual_address=START + cursor + disp)
        row.update(bytes_hex=image[at:cursor].hex(), next_image_offset=cursor)
        rows.append(row)
    require(cursor == len(image) and len(rows) == 37 and
            all(labels[key] == symbols[key] for key in labels.keys() & symbols.keys()),
            "wrong traversal boundaries")
    targets = {**symbols, **labels}
    for row in rows:
        if "target_label" in row:
            require(row["target_virtual_address"] == targets[row["target_label"]],
                    f"wrong signed target at +{row['image_offset']}")
    require(sha(image) == IMAGE_SHA, "wrong rom_names_to digest")
    return rows, labels


def path_counts(rows):
    index = {r["image_offset"]: r for r in rows}

    def segment(start, terminal, positive):
        pc, seen = start, set()
        while True:
            require(pc in index and pc not in seen, "invalid traversal path")
            seen.add(pc)
            row = index[pc]
            if row["assembly"] == terminal:
                return len(seen), row["next_image_offset"]
            op = row["assembly"].split()[0]
            require(op not in ("call", "ret"), "unexpected traversal exit")
            jump = op == "jmp" or (op == "jne" and positive)
            pc = row["target_virtual_address"] - START if jump else row["next_image_offset"]

    empty, _ = segment(0, "ret", False)
    before, resume = segment(0, "call ca_f_rom_name", True)
    after, _ = segment(resume, "jmp ca_f_rom_names_to", True)
    require((empty, before, resume, after) == (14, 14, 70, 17), "wrong traversal segments")
    return {"zero_count": empty, "through_reader_call": before, "reader_return_offset": resume,
            "through_tail_jump": after, "positive_iteration_excluding_reader": before + after}


def check_relocation(address):
    require(address + 8 <= START or address >= END, "relocation overlaps rom_names_to")


def check_rocq(source, image):
    matches = re.findall(r"^Definition romNamesBytes : list Z :=\s*\[([\d;\s]+)\]\.", source, re.M)
    require(len(matches) == 1 and bytes(map(int, matches[0].split(";"))) == image, "wrong Rocq romNamesBytes")
    require(f"Definition romNamePC b := W (b + {READER})." in source, "wrong Rocq romNamePC")


def check(elf, assembly):
    prior = check_entry(elf, assembly)
    binary, source = elf.read_bytes(), assembly.read_bytes()
    require(sha(binary) == prior["elf_sha256"] and sha(source) == prior["assembly_sha256"]
            and prior["instructions"][-1]["target_virtual_address"] == START, "wrong caller")
    for name in READER_SHA:
        raw = (assembly.parent / "staged" / name).read_bytes()
        require(sha(raw) == STAGED[name] and declaration(raw, name) == prior["callee_sha256"],
                "staged export changed")
    count = prior["dynamic_relocations_inspected"]
    symbols = check_tables(binary, count, symbols=SYMBOLS, relocation=check_relocation)
    mapping = prior["load_mapping"]
    base = mapping["virtual_address"]
    require(all(base <= a < base + mapping["file_size"] for a in symbols.values()),
            "traversal or target outside executable PT_LOAD")
    delta = mapping["file_offset"] - base
    require(delta + START == 0x252134, "wrong traversal file offset")
    image = binary[delta + START:delta + END]
    lines = source.decode("ascii").splitlines()
    require(lines[181012-1] == "ca_f_rom_name:", "wrong reader label")
    rows, labels = verify(image, lines[FIRST_LINE-1:END_LINE], symbols, prior["base_disp"], prior["length_disp"])
    rocq = ROCQ.read_bytes()
    check_rocq(rocq.decode(), image)
    return {
        "scope": "Finite wrapper comparison. Counts exclude execution of rom_name and its callees.",
        "proof_acceptance": False, "full_port_complete": False,
        "elf_sha256": sha(binary), "assembly_sha256": sha(source), "staged_sha256": STAGED,
        "extractor_sha256": sha(Path(__file__).read_bytes()), "rocq_source_sha256": sha(rocq),
        "function_index": 1457, "function_sha256": prior["callee_sha256"],
        "reader_index": 1456, "reader_sha256": READER_SHA,
        "symbols": symbols, "labels": labels, "load_mapping": mapping, "image_file_offset": delta + START,
        "image_virtual_start": START, "image_virtual_end_exclusive": END,
        "image_bytes": len(image), "image_hex": image.hex(), "image_sha256": sha(image),
        "dynamic_relocations_inspected": count, "dynamic_relocations_in_image": 0,
        "array": prior["array"], "position": prior["position"],
        "base_disp": prior["base_disp"], "length_disp": prior["length_disp"],
        "instructions": rows, "path_counts": path_counts(rows),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elf", type=Path, required=True)
    parser.add_argument("--assembly", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(check(args.elf, args.assembly), indent=2))
