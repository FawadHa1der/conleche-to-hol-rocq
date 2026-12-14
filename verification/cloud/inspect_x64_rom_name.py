#!/usr/bin/env python3
"""Compare the two initial rom_name CALL paths to the pinned staged sources and ELF.

The 148-byte prefix includes the skipped anonymous return block. Check its
outgoing jump against the epilogue separately, without assuming the middle
of the reader or any callee has executed.
"""
import argparse
import json
from pathlib import Path
import re
import struct

from inspect_x64_check_mode import check_tables
from inspect_x64_pin_loop import offsets, source_pins
from inspect_x64_rom_names import (
    READER as START, READER_SHA, STAGED, START as WRAPPER, SYMBOLS as NAMES, check as check_names,
)
from inspect_x64_setup_guard import require, sha

FIRST_LINE, LAST_LINE = 181012, 181045
ANON, END, EPILOGUE = 0x2063F8, 0x252E0F, 0x25312F
SYMBOLS = {"ca_f_rom_name": START, "ca_f_rom_names_to": WRAPPER, "ca_f_intern_nanon": ANON,
           "ca_exhausted": NAMES["ca_exhausted"], "ca_error": NAMES["ca_error"]}
ROCQ = Path(__file__).resolve().parents[2] / "rocq/X64RomNameBytes.v"
IMAGE_SHA = "e86462735c179e408a6a69f3ee312a3e29b81a24e94c9ad1ba46685e4d1c5656"
AFTER_PARENT = bytes.fromhex("488944241048897c2418")
RELEASE = bytes.fromhex("4883c470c3")
TRANSFERS = {"0f82": 4, "0f83": 4, "75": 1, "e8": 4, "0f86": 4, "e9": 4, "eb": 1}


def declarations(raw, name):
    functions = [s for s in raw.splitlines() if s.startswith(b"fn ")]
    inlined = name == "checker-inlined.prog"
    prefix = (f"fn rom_name 1 {13 if inlined else 6} (seq (set 1 (l8 244 (v 0))) "
              "(seq (if (cmp eq (v 1) (c 0)) (seq (call (2) intern_nanon ()) "
              "(seq (if (cmp ule (c 4294967296) (v 2)) abort skip) "
              "(ret (v 2) (b add (v 0) (c 1))))) skip) "
              "(seq (call (2 3) rom_name ((b add (v 0) (c 1)))) ")
    require(len(functions) == 1819 and functions[1456].startswith(prefix.encode()) and
            sha(functions[1456]) == READER_SHA[name], "wrong reader declaration")
    require(functions[824].startswith(b"fn intern_nanon 0 6 "), "wrong anonymous callee")
    return source_pins(raw, inlined), functions[824]


def read_staged(staged):
    blobs = {name: (staged / name).read_bytes() for name in STAGED}
    require({name: sha(raw) for name, raw in blobs.items()} == STAGED, "staged export changed")
    pins, anon = declarations(blobs["checker.prog"], "checker.prog")
    require((pins, anon) == declarations(blobs["checker-inlined.prog"], "checker-inlined.prog"),
            "different pin literal or anonymous callee")
    fields = offsets(json.loads(blobs["checker-table.json"]), pins)
    return pins, sha(anon), fields


def layout(base, length):
    return [
        ("", "ca_f_rom_name:"),
        ("4889e0", "movq %rsp, %rax"),
        ("492b4708", "subq 8(%r15), %rax"),
        ("4883f878", "cmpq $120, %rax"),
        ("0f82", "jb ca_exhausted"),
        ("4883ec70", "subq $112, %rsp"),
        ("48893c24", "movq %rdi, (%rsp)"),
        ("488b0424", "movq (%rsp), %rax"),
        ("493b87" + struct.pack("<i", length).hex(), f"cmpq {length}(%r15), %rax"),
        ("0f83", "jae ca_error"),
        ("498b4f" + struct.pack("<b", base).hex(), f"movq {base}(%r15), %rcx"),
        ("480fb60401", "movzbq (%rcx,%rax,1), %rax"),
        ("4889442408", "movq %rax, 8(%rsp)"),
        ("48837c240800", "cmpq $0, 8(%rsp)"),
        ("75", "jne .Lca_rom_name_21E"),
        ("4983ee01", "subq $1, %r14"),
        ("0f82", "jb ca_exhausted"),
        ("e8", "call ca_f_intern_nanon"),
        ("4889442410", "movq %rax, 16(%rsp)"),
        ("48b80000000001000000", "movq $4294967296, %rax"),
        ("483b442410", "cmpq 16(%rsp), %rax"),
        ("0f86", "jbe ca_error"),
        ("488b3c24", "movq (%rsp), %rdi"),
        ("4883c701", "addq $1, %rdi"),
        ("488b442410", "movq 16(%rsp), %rax"),
        ("e9", "jmp .Lca_rom_name_0R"),
        ("eb", "jmp .Lca_rom_name_21X"),
        ("", ".Lca_rom_name_21E:"),
        ("", ".Lca_rom_name_21X:"),
        ("488b3c24", "movq (%rsp), %rdi"),
        ("4883c701", "addq $1, %rdi"),
        ("4983ee01", "subq $1, %r14"),
        ("0f82", "jb ca_exhausted"),
        ("e8", "call ca_f_rom_name"),
    ]


def verify(image, lines, symbols, base, length):
    require(symbols == SYMBOLS and len(image) == END - START, "wrong reader symbols or extent")
    plan = layout(base, length)
    require(lines == [s for _, s in plan], "wrong reader assembly")
    cursor, labels, rows = 0, {".Lca_rom_name_0R": EPILOGUE}, []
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
    require(len(rows) == 31 and cursor == len(image), "wrong reader instruction coverage")
    targets = {**symbols, **labels}
    for row in rows:
        if "target_label" in row:
            require(row["target_virtual_address"] == targets[row["target_label"]],
                    f"wrong signed target at +{row['image_offset']}")
    require(sha(image) == IMAGE_SHA, "wrong reader prefix digest")
    return rows, labels


def first_calls(rows, pins):
    """Follow only successful guard fallthroughs and the actual pin tag branch."""
    index = {r["image_offset"]: r for r in rows}
    calls = []
    for cursor, tag in enumerate(pins[:2]):
        pc, seen = 0, set()
        while pc in index and pc not in seen:
            seen.add(pc)
            row = index[pc]
            verb = row["assembly"].split()[0]
            if verb == "call":
                calls.append({"cursor": cursor, "tag": tag, "steps": len(seen),
                              "target": row["target_label"], "return_offset": row["next_image_offset"]})
                break
            require(verb != "jmp", "unexpected reader exit")
            pc = (row["target_virtual_address"] - START if verb == "jne" and tag
                  else row["next_image_offset"])
        else:
            raise ValueError("invalid reader prefix path")
    require([(c["tag"], c["steps"], c["target"], c["return_offset"]) for c in calls] ==
            [(1, 19, "ca_f_rom_name", 148), (0, 17, "ca_f_intern_nanon", 79)],
            "wrong first reader calls")
    return calls


def check_relocation(address):
    require(address + 8 <= START or address >= END + len(AFTER_PARENT),
            "relocation overlaps reader prefix or return site")
    require(address + 8 <= EPILOGUE or address >= WRAPPER, "relocation overlaps reader epilogue")


def check_rocq(source, image):
    matches = re.findall(r"^Definition romNameBytes : list Z :=\s*\[([\d;\s]+)\]\.", source, re.M)
    require(len(matches) == 1 and bytes(map(int, matches[0].split(";"))) == image, "wrong Rocq romNameBytes")
    require(f"Definition anonPC b := W (b + {ANON})." in source, "wrong Rocq anonPC")


def check(elf, assembly):
    prior = check_names(elf, assembly)
    binary, source = elf.read_bytes(), assembly.read_bytes()
    require(sha(binary) == prior["elf_sha256"] and sha(source) == prior["assembly_sha256"]
            and prior["instructions"][16]["target_virtual_address"] == START, "wrong traversal caller")
    count = prior["dynamic_relocations_inspected"]
    symbols = check_tables(binary, count, symbols=SYMBOLS, relocation=check_relocation)
    mapping = prior["load_mapping"]
    base = mapping["virtual_address"]
    require(all(base <= a < base + mapping["file_size"] for a in symbols.values()),
            "reader or target outside executable PT_LOAD")
    delta = mapping["file_offset"] - base
    require(delta + START == 0x251D7B, "wrong reader file offset")
    pins, anon_sha, (pin_base, pin_len, rom_base, at) = read_staged(assembly.parent / "staged")
    image = binary[delta + START:delta + END]
    lines = source.decode("ascii").splitlines()
    require(lines[111117-1] == "ca_f_intern_nanon:" and
            lines[LAST_LINE:LAST_LINE+2] == ["movq %rax, 16(%rsp)", "movq %rdi, 24(%rsp)"] and
            binary.startswith(AFTER_PARENT, delta + END), "wrong callee or parent return site")
    require(lines[181231-1:181234] == [".Lca_rom_name_0R:", "addq $112, %rsp", "ret", "ca_f_rom_names_to:"]
            and binary[delta + EPILOGUE:delta + WRAPPER] == RELEASE, "wrong reader epilogue")
    rows, labels = verify(image, lines[FIRST_LINE-1:LAST_LINE], symbols, pin_base, pin_len)
    rocq = ROCQ.read_bytes()
    check_rocq(rocq.decode(), image)
    return {
        "scope": "Finite reader prefix comparison. Counts assume sufficient stack and fuel at both calls.",
        "proof_acceptance": False, "full_port_complete": False,
        "elf_sha256": sha(binary), "assembly_sha256": sha(source), "staged_sha256": STAGED,
        "extractor_sha256": sha(Path(__file__).read_bytes()), "rocq_source_sha256": sha(rocq),
        "reader_index": 1456, "reader_sha256": READER_SHA, "anon_index": 824, "anon_sha256": anon_sha,
        "symbols": symbols, "labels": labels, "load_mapping": mapping, "image_file_offset": delta + START,
        "image_virtual_start": START, "image_virtual_end_exclusive": END, "image_sha256": sha(image),
        "image_bytes": len(image), "image_hex": image.hex(), "return_site_hex": AFTER_PARENT.hex(),
        "epilogue_hex": RELEASE.hex(), "dynamic_relocations_inspected": count,
        "dynamic_relocations_in_image": 0, "array": 244, "base_disp": pin_base, "length_disp": pin_len,
        "pin_bytes": len(pins), "pin_sha256": sha(pins), "pin_rom_disp": rom_base + at,
        "raw_data_index": 6, "inlined_data_index": 1, "pin_prefix_hex": pins[:12].hex(),
        "instructions": rows, "first_calls": first_calls(rows, pins),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elf", type=Path, required=True)
    parser.add_argument("--assembly", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(check(args.elf, args.assembly), indent=2))
