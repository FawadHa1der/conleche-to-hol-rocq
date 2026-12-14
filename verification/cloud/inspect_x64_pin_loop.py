#!/usr/bin/env python3
"""Check the inlined pb_check loop from cap_check's return to CALL presize_tables.

The staged programs supply the byte literals. The descriptor table locates
them in ROM and the ELF setup stores must write the same bytes. Instruction
and successful path counts are finite checks, separate from runtime proofs.
"""
import argparse
import json
from pathlib import Path
import struct

from inspect_x64_cap_body import RETURN, STAGED, check as check_cap, table_positions
from inspect_x64_check_mode import CHECK_A, SYMBOLS as MODE, check_tables
from inspect_x64_setup_guard import require, sha
from inspect_x64_setup_stores import END as STORES, TAIL, check_range, encoding

FIRST_LINE, LAST_LINE = 49938, 49971
END, FILE_OFFSET = 0x1C2592, 0x1C14E1
IMAGE_SHA = "a112eaa2ee91fb9bb9b47d82252a9ec5d7ab8407f235a5de304fee3b3e306cbf"
PIN_SHA = "efb0c7e404dfcb29d665c2b098a625c4488af6f463c9a18a87d9f3cf9d64f869"
SYMBOLS = {"ca_f_check_a": CHECK_A, "ca_error": MODE["ca_error"],
           "ca_exhausted": MODE["ca_exhausted"], "ca_f_presize_tables": 0x245A39}
LIMIT = 21375
HEAD = ".Lca_check_a_2122521H"
EXIT = ".Lca_check_a_2122521X"
TRANSFERS = {"73": 1, "eb": 1, "e9": 4, "0f83": 4, "0f85": 4, "0f82": 4, "e8": 4}


def source_pins(raw, inlined):
    rows = raw.decode("ascii").splitlines()
    functions = [s for s in rows if s.startswith("fn ")]
    ref = 1 if inlined else 6
    literals = [s.split()[2] for s in rows if s.startswith(f"data {ref} ")]
    require(len(literals) == 1, "missing or duplicate pin literal")
    pins = bytes.fromhex(literals[0])
    require(len(pins) == LIMIT and sha(pins) == PIN_SHA, "wrong pin literal")
    require(len(functions) == 1819 and functions[1326].startswith("fn presize_tables 0 "),
            "wrong presize_tables index")

    def loop(i):
        return (f"(while (cmp ult (v {i}) (c {LIMIT})) "
                f"(seq (if (cmp ne (l8 244 (v {i})) (ldc {ref} (v {i}))) abort skip) "
                f"(set {i} (b add (v {i}) (c 1)))))")

    guard = f"(if (cmp ult (n8 244) (c {LIMIT})) abort "
    require(functions[1237] == "fn pb_check 0 1 (seq " + guard + "skip) (seq " +
            loop(0) + " (ret (c 0))))", "wrong pb_check loop")
    if inlined:
        zeros = "(seq (set 5 (c 0)) " * 4 + "skip))))"
        body = (f"(seq {zeros} (seq skip {guard}(seq skip (seq {loop(5)} "
                "(seq (set 2 (c 0)) skip))))))")
    else:
        body = "(call (2) pb_check ())"
    prefix = (f"fn check_a 1 {6 if inlined else 5} (seq (call (2) cap_check ()) "
              f"(seq {body} (seq (call (2) presize_tables ()) ")
    require(functions[174].startswith(prefix), "wrong check_a sequence")
    return pins


def offsets(table, pins):
    table_positions(table)  # includes lmap lookup of byte array 244
    p = table["arrAt"].index([244, False])
    count = table["nb"] + table["nw"]
    base, length, rom_base = 16 + 8 * p, 16 + 8 * (count + p), 16 + 24 * count
    rom = bytes.fromhex(table["rom"])
    start = rom.find(pins)
    require(len(rom) == table["romLen"] == 38474 and start >= 0 and start + LIMIT == len(rom),
            "wrong pin suffix in ROM")
    require((base, length, rom_base + start) == (24, 1488, 21507), "wrong pin offsets")
    return base, length, rom_base, start


def read_staged(staged):
    blobs = {name: (staged / name).read_bytes() for name in STAGED}
    require({name: sha(b) for name, b in blobs.items()} == STAGED, "staged export changed")
    pins = source_pins(blobs["checker.prog"], False)
    require(pins == source_pins(blobs["checker-inlined.prog"], True), "pin arrays differ")
    table = json.loads(blobs["checker-table.json"])
    return offsets(table, pins), bytes.fromhex(table["rom"])


def setup(stores, lines, fields, rom):
    base, length, rom_base, _ = fields
    for disp, reg, at in [(base, "rdx", 37), (length, "rcx", 3629)]:
        (line, code), = encoding(disp, "reg", reg)[1]
        require(lines.count(line) == 1 and stores.startswith(code, at), "wrong setup register store")
    # Pack all ROM words, including the unaligned first pin and final partial word.
    words = [entry for i in range(0, len(rom), 8)
             for entry in encoding(rom_base + i, "imm", int.from_bytes(rom[i:i+8], "little"))[1]]
    require(lines[-len(words):] == [line for line, _ in words] and
            stores.endswith(b"".join(code for _, code in words)), "wrong setup ROM stores")


def layout(fields):
    base, length, rom_base, start = fields
    rom = rom_base + start

    def le(n):
        return struct.pack("<i", n).hex()

    return [
        ("4889442410", "movq %rax, 16(%rsp)"),
        *[("48c744242800000000", "movq $0, 40(%rsp)")] * 4,
        ("4981bf" + le(length) + le(LIMIT), f"cmpq ${LIMIT}, {length}(%r15)"),
        ("73", "jae .Lca_check_a_2122E"),
        ("e9", "jmp ca_error"),
        ("eb", "jmp .Lca_check_a_2122X"),
        ("", ".Lca_check_a_2122E:"),
        ("", HEAD + ":"),
        ("48817c2428" + le(LIMIT), f"cmpq ${LIMIT}, 40(%rsp)"),
        ("73", "jae " + EXIT),
        ("488b442428", "movq 40(%rsp), %rax"),
        ("493b87" + le(length), f"cmpq {length}(%r15), %rax"),
        ("0f83", "jae ca_error"),
        ("498b4f" + bytes([base]).hex(), f"movq {base}(%r15), %rcx"),
        ("480fb60401", "movzbq (%rcx,%rax,1), %rax"),
        ("488b4c2428", "movq 40(%rsp), %rcx"),
        ("4881f9" + le(LIMIT), f"cmpq ${LIMIT}, %rcx"),
        ("0f83", "jae ca_error"),
        ("490fb68c0f" + le(rom), f"movzbq {rom}(%r15,%rcx,1), %rcx"),
        ("4839c8", "cmpq %rcx, %rax"),
        ("0f85", "jne ca_error"),
        ("488344242801", "addq $1, 40(%rsp)"),
        ("4983ee01", "subq $1, %r14"),
        ("0f82", "jb ca_exhausted"),
        ("eb", "jmp " + HEAD),
        ("", EXIT + ":"),
        ("48c744241000000000", "movq $0, 16(%rsp)"),
        ("", ".Lca_check_a_2122X:"),
        ("4983ee01", "subq $1, %r14"),
        ("0f82", "jb ca_exhausted"),
        ("e8", "call ca_f_presize_tables"),
    ]


def check_relocation(address):
    require(address + 8 <= RETURN or address >= END, "relocation overlaps pin loop")


def verify(image, lines, symbols, fields):
    require(symbols == SYMBOLS and len(image) == END - RETURN, "wrong pin-loop symbols or extent")
    plan = layout(fields)
    require(lines == [s for _, s in plan], "wrong pin-loop assembly")
    rows, local, cursor = [], {}, 0
    for line, (code, source) in enumerate(plan, FIRST_LINE):
        if not code:
            local[source[:-1]] = RETURN + cursor
            continue
        at = cursor
        opcode = bytes.fromhex(code)
        require(image.startswith(opcode, at), f"wrong opcode or operand at +{at}")
        cursor += len(opcode)
        row = {"image_offset": at, "source_line": line, "assembly": source}
        if code in TRANSFERS:
            width = TRANSFERS[code]
            disp = int.from_bytes(image[cursor:cursor+width], "little", signed=True)
            cursor += width
            row.update(displacement=disp, target_label=source.split()[1],
                       target_virtual_address=RETURN + cursor + disp)
        row.update(bytes_hex=image[at:cursor].hex(), next_image_offset=cursor)
        rows.append(row)
    require(cursor == len(image), "wrong presize_tables return word")
    targets = {**symbols, **local}
    for row in rows:
        if "target_label" in row:
            require(row["target_virtual_address"] == targets[row["target_label"]],
                    f"wrong signed target at +{row['image_offset']}")
    require(sha(image) == IMAGE_SHA, "wrong pin-loop digest")
    return rows, local


def success_segments(rows, local):
    """Follow the checked edges for entry, one matching byte and the final test."""
    instructions = {RETURN + row["image_offset"]: row for row in rows}

    def segment(pc, stop, done):
        seen = set()
        while not seen or pc != stop:
            require(pc in instructions and pc not in seen, "invalid pin path")
            seen.add(pc)
            row = instructions[pc]
            verb = row["assembly"].split()[0]
            target = row.get("target_label")
            taken = (verb in ("jmp", "call") or target == ".Lca_check_a_2122E"
                     or (target == EXIT and done))
            pc = row["target_virtual_address"] if taken else RETURN + row["next_image_offset"]
        return len(seen)

    head = local[HEAD]
    return (segment(RETURN, head, False), segment(head, head, False),
            segment(head, SYMBOLS["ca_f_presize_tables"], True))


def check(elf, assembly):
    cap = check_cap(elf, assembly)
    binary, source = elf.read_bytes(), assembly.read_bytes()
    require(sha(binary) == cap["elf_sha256"] and sha(source) == cap["assembly_sha256"]
            and cap["return_address_from_stack"] == RETURN, "wrong cap_check predecessor")
    count = cap["dynamic_relocations_inspected"]
    check_range(binary, count)
    symbols = check_tables(binary, count, symbols=SYMBOLS, relocation=check_relocation)
    mapping = cap["load_mapping"]
    base = mapping["virtual_address"]
    require(all(base <= a < base + mapping["file_size"] for a in [STORES, END, *symbols.values()]),
            "pin loop or target outside executable PT_LOAD")
    delta = mapping["file_offset"] - base
    require(delta + RETURN == FILE_OFFSET, "wrong pin-loop file position")
    image = binary[FILE_OFFSET:delta + END]
    lines = source.decode("ascii").splitlines()
    require(lines[168878-1] == "ca_f_presize_tables:" and lines[LAST_LINE] == "movq %rax, 16(%rsp)",
            "wrong presize_tables label or return address")
    fields, rom = read_staged(assembly.parent / "staged")
    setup(binary[delta + STORES:delta + TAIL],
          lines[lines.index("ca_setup:"):lines.index("ca_abi_decline:")-3], fields, rom)
    rows, local = verify(image, lines[FIRST_LINE-1:LAST_LINE], symbols, fields)
    # Sufficient length, matching prefix, fuel for every back edge and the CALL.
    # The final loop test takes its exit after exactly LIMIT successful iterations.
    entry, iteration, exit_steps = success_segments(rows, local)
    require((entry, iteration, exit_steps) == (7, 17, 6), "wrong path lengths")
    return {
        "scope": "Finite artifact comparison through CALL, before the first presize_tables fetch.",
        "proof_acceptance": False, "full_port_complete": False,
        "elf_sha256": sha(binary), "assembly_sha256": sha(source), "staged_sha256": STAGED,
        "extractor_sha256": sha(Path(__file__).read_bytes()), "load_mapping": mapping,
        "symbols": symbols, "local_labels": local, "image_file_offset": FILE_OFFSET,
        "image_virtual_start": RETURN, "image_virtual_end_exclusive": END,
        "image_bytes": len(image), "image_sha256": sha(image), "image_hex": image.hex(),
        "source_first_line_one_based": FIRST_LINE, "source_last_line_one_based": LAST_LINE,
        "dynamic_relocations_inspected": count, "dynamic_relocations_in_image": 0,
        "pin_bytes": LIMIT, "pin_sha256": PIN_SHA, "array": 244,
        "pin_base_disp": fields[0], "pin_length_disp": fields[1], "rom_base_disp": fields[2],
        "rom_index": fields[3], "pin_rom_disp": fields[2] + fields[3], "rom_sha256": sha(rom),
        "path_conditions": ["mapped stack, descriptor and pin bytes", "pins start with the ROM literal",
                            f"unsigned R14 at least {LIMIT + 1}"],
        "entry_steps": entry, "iteration_steps": iteration, "exit_steps": exit_steps,
        "success_steps": entry + iteration * LIMIT + exit_steps, "instructions": rows,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elf", type=Path, required=True)
    parser.add_argument("--assembly", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(check(args.elf, args.assembly), indent=2))
