#!/usr/bin/env python3
"""Extract a bounded immutable image from the already validated actual ELF.

Read-only artifact inspection: no assembler, compiler, native binary or proof
tool is executed. The ELF parser is an evidence extractor, not a verified
loader. A later Rocq proof must check every embedded decoding equation.
"""
import argparse
import hashlib
import json
import struct
from pathlib import Path

ELF_SHA = "1f435d5f40e0648523c830f0c00c7e3c788df4f9b315cf17f76f24965f1fa9a6"
ASM_SHA = "87089d5c952182bd43d0347dcf3876c0d722c35400468721f475b0737e783adf"
START, DECLINE, END = 0x198F36, 0x198FB3, 0x198FC2


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def inspect(elf, assembly):
    require(sha(elf) == ELF_SHA, "actual validated ELF identity changed")
    require(sha(assembly) == ASM_SHA, "pinned checker.s identity changed")
    require(elf[:16] == b"\x7fELF\x02\x01\x01" + bytes(9), "unexpected ELF ident")
    head = struct.unpack_from("<HHIQQQIHHHHHH", elf, 16)
    typ, machine, version, entry, phoff, shoff, flags, ehsize, phsize, phnum, shsize, shnum, shstr = head
    require((typ, machine, version, ehsize, phsize, shsize) == (3, 62, 1, 64, 56, 64), "expected ELF64 LE x86-64 PIE")
    require(phoff + phnum * phsize <= len(elf) and shoff + shnum * shsize <= len(elf), "ELF table out of bounds")
    segments = [struct.unpack_from("<IIQQQQQQ", elf, phoff + i * phsize) for i in range(phnum)]
    sections = [struct.unpack_from("<IIQQQQIIQQ", elf, shoff + i * shsize) for i in range(shnum)]
    for section in sections:
        if section[1] != 8:  # SHT_NOBITS has no file payload.
            require(section[4] + section[5] <= len(elf), "section out of bounds")
    mappings = [p for p in segments if p[0] == 1 and p[3] <= START and END <= p[3] + p[5]]
    require(len(mappings) == 1, "image must lie in one file-backed PT_LOAD")
    mapping = mappings[0]
    require(mapping[1] == 5, "code PT_LOAD must be readable/executable, not writable")
    file_start = mapping[2] + START - mapping[3]
    code = elf[file_start:file_start + END - START]
    require(len(code) == 140, "wrong image size")
    symbols = {}
    for section in sections:
        if section[1] not in (2, 11):
            continue
        require(section[9] == 24 and section[5] % 24 == 0 and section[6] < shnum, "bad symbol table")
        strings = sections[section[6]]
        strings = elf[strings[4]:strings[4] + strings[5]]
        for offset in range(section[4], section[4] + section[5], 24):
            name, info, other, index, value, size = struct.unpack_from("<IBBHQQ", elf, offset)
            require(name < len(strings) and b"\0" in strings[name:], "bad symbol string")
            name = strings[name:strings.index(0, name)].decode("ascii")
            if name in ("ca_start", "ca_drv_decline"):
                record = {"virtual_address": value, "size": size, "section_index": index, "info": info}
                require(name not in symbols or symbols[name] == record, "conflicting target symbols")
                symbols[name] = record
    require(symbols["ca_start"]["virtual_address"] == START, "ca_start moved")
    require(symbols["ca_drv_decline"]["virtual_address"] == DECLINE, "ca_drv_decline moved")
    relocations = 0
    for section in sections:
        if section[1] not in (4, 9):
            continue
        stride = 24 if section[1] == 4 else 16
        require(section[9] == stride and section[5] % stride == 0, "bad relocation table")
        for offset in range(section[4], section[4] + section[5], stride):
            target = struct.unpack_from("<Q", elf, offset)[0]
            require(not START <= target < END, "code slice contains dynamic relocation")
            relocations += 1
    instructions = [
        (0, "48b810000000b0050000", "Mov64 RAX (Imm 6253472382992)"),
        (10, "4939c1", "Cmp R9 RAX"),
        (13, "726e", "JumpIf CB relative +110; next offset15; target offset125"),
        (125, "48c7c000000000", "Mov64 RAX (signExtend32 0)"),
        (132, "48c7c201000000", "Mov64 RDX (signExtend32 1)"),
        (139, "c3", "Ret"),
    ]
    rows = []
    for offset, expected, meaning in instructions:
        raw = bytes.fromhex(expected)
        require(code[offset:offset + len(raw)] == raw, "actual instruction bytes disagree")
        rows.append({"image_offset": offset, "virtual_address": START + offset,
                     "file_offset": file_start + offset, "bytes_hex": raw.hex(),
                     "next_image_offset": offset + len(raw), "intended_decode": meaning})
    lines = assembly.decode("ascii").splitlines(keepends=True)
    first = lines.index("ca_start:\n")
    decline = lines.index("ca_drv_decline:\n")
    excerpt = "".join(lines[first:decline + 4]).encode("ascii")
    require(lines[decline + 3].strip() == "ret", "unexpected decline source block")
    receipt = {
        "status": "source_and_artifact_inspection_only_no_proof_acceptance",
        "elf_sha256": ELF_SHA, "elf_bytes": len(elf), "assembly_sha256": ASM_SHA,
        "elf_type": "ET_DYN", "machine": "EM_X86_64", "entry_virtual_address": entry,
        "symbols": symbols, "load_mapping": {"file_offset": mapping[2], "virtual_address": mapping[3],
            "file_size": mapping[5], "memory_size": mapping[6], "flags": mapping[1]},
        "image_virtual_start": START, "image_virtual_end_exclusive": END,
        "image_file_offset": file_start, "image_bytes": len(code), "image_sha256": sha(code),
        "image_decimal_bytes": list(code), "dynamic_relocations_inspected": relocations,
        "dynamic_relocations_in_image": 0, "instructions": rows,
        "source_first_line_one_based": first + 1, "source_last_line_one_based": decline + 4,
        "source_excerpt_sha256": sha(excerpt),
        "pie_mapping": "runtime address = load_bias + ELF virtual_address; proof requires nonnegative bias and no uint64 wrap through image end",
        "trust_boundary": "Extraction/hashes bind external file bytes; Rocq numeral/decoder equations must be independently kernel checked. ELF loading, OS execution, and hardware ISA correspondence remain external.",
        "proof_acceptance": False, "full_port_complete": False,
    }
    return code, excerpt, receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elf", type=Path, required=True)
    parser.add_argument("--assembly", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    code, excerpt, receipt = inspect(args.elf.read_bytes(), args.assembly.read_bytes())
    require(not args.output.exists() and not args.output.is_symlink(), "output must be new")
    args.output.mkdir(parents=True)
    receipt["extractor_sha256"] = sha(Path(__file__).read_bytes())
    (args.output / "decline-image.bin").write_bytes(code)
    (args.output / "decline-source.s").write_bytes(excerpt)
    (args.output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"output": str(args.output), "image_sha256": sha(code), "proof_acceptance": False}))


if __name__ == "__main__":
    main()
