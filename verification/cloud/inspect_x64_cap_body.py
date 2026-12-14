#!/usr/bin/env python3
"""Check ca_f_cap_check against both L exports, the descriptor table and ELF.

Reconstruct all instructions and labels, including every branch to ca_abort
and the skipped zero-result block. Emit only compact per-guard data.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import struct
from typing import NamedTuple

from inspect_x64_check_a_cap import CAP, RETURN, check as check_caller
from inspect_x64_check_mode import check_tables
from inspect_x64_setup_guard import require, sha

END, ABORT, FILE_OFFSET = 0x1BF556, 0x1AE8E2, 0x1BCB7F
FIRST_LINE, END_LINE = 46371, 47343
IMAGE_SHA = "fc1c108e7b3cc5e95b3cbbc7f0370afbde7c09ba15fbfb0401555e2a6756bac3"
SYMBOLS = {"ca_f_cap_check": CAP, "ca_f_caps_eq": END, "ca_abort": ABORT}
STAGED = {
    "checker.prog": "80d245634197fc34ed64228ed34f90619e3df50cd3133399542fff8a8a80c789",
    "checker-inlined.prog": "736a6835419b689a99a17dc51cf8c3982a4a91283e772c9a8377b205059a8f12",
    "checker-table.json": "35e74376e071819b9129c2c5f807c946cc8852732f3157144b7eca8a65a47bda",
}
TAIL = [("minimum", 1, False), ("nonzero", 67, False), ("nonzero", 68, False),
        ("pool", 0, False), ("pool", 0, True)]
LIMITS = {"plain": 1 << 62, "cons": (1 << 61) - 18, "pool": 1 << 40}
BRANCH = {"minimum": "jb", "nonzero": "je"}
OPCODES = {"jbe": b"\x0f\x86", "jb": b"\x0f\x82", "je": b"\x0f\x84"}
FIELDS = ["offset", "line", "kind", "array", "high", "disp32", "rel32", "steps"]


class Guard(NamedTuple):
    kind: str
    array: int
    high: bool
    disp32: int
    abi_size: int


def check_relocation(address):
    require(address + 8 <= CAP or address >= END, "relocation overlaps ca_f_cap_check")


def declaration(raw):
    rows = [s for s in raw.decode("ascii").splitlines() if s.startswith("fn ")]
    indices = [i for i, row in enumerate(rows) if row.startswith("fn cap_check ")]
    require(len(rows) == 1819 and indices == [143] and rows[143].startswith("fn cap_check 0 0 "),
            "cap_check identity or signature changed")
    return rows[143].split(" ", 4)[4]


def clause(kind, array, high):
    length = f"(n64t {array} (c 1))" if high else f"(n64 {array})"
    if kind == "minimum":
        condition = f"ult {length} (c 256)"
    elif kind == "nonzero":
        condition = f"eq {length} (c 0)"
    else:
        operand = f"(b sub {length} (c 18))" if kind == "cons" else length
        condition = f"ule (c {LIMITS[kind]}) {operand}"
    return f"(seq (if (cmp {condition}) (abort (c 576)) skip) "


def table_positions(table):
    # Check every physical position against both arrAt and the binary tree.
    arrays = [tuple(pair) for pair in table["arrAt"]]
    require((table["nb"], table["nw"]) == (2, 181) and len(arrays) == 183
            and len(set(arrays)) == 183 and arrays[:2] == [(243, False), (244, False)]
            and arrays[-1] == (1, False) and table["tbl"] == [1, 43072], "wrong ABI table")
    for p, (array, high) in enumerate(arrays):
        key = 2 * array + high
        node = table["lmap"]
        while node is not None and key != node[1]:
            node = node[0 if key < node[1] else 3]
        require(node is not None and node[2] == p, f"wrong descriptor position {p}")
    return {key: p for p, key in enumerate(arrays) if p >= 2}


def guards(body, table):
    positions = table_positions(table)
    mins = dict(table["mins"])
    require(len(mins) == len(table["mins"]) and mins.get(2) == 256, "wrong ABI table minimum")
    # Order by tier then array, independently of table position.
    ordered = sorted(positions, key=lambda key: (key[1], key[0]))
    specs = [("slot", a, h) for a, h in ordered] + TAIL
    at, groups = 0, []
    for kind, array, high in specs:
        if kind == "slot":
            kind = "cons" if body.startswith(clause("cons", array, high), at) else "plain"
        expected = clause(kind, array, high)
        require(body.startswith(expected, at), f"wrong L condition {len(groups)}")
        at += len(expected)
        p = positions[array, high]
        low = positions[array, False]
        require(p == low + int(high), "high-tier SIB does not select the next descriptor")
        # AguaLTable.dlen starts after two words and 183 base addresses.
        disp = 16 + 8 * (table["nb"] + table["nw"] + low)
        size = mins[2] if (array, high) == (1, False) else 1 << 32
        groups.append(Guard(kind, array, high, disp, size))
    require(body[at:] == "(ret (c 0))" + ")" * 186, "wrong capacity return or extra code")
    return groups


def read_guards(staged):
    blobs = {name: (staged / name).read_bytes() for name in STAGED}
    require({name: sha(blob) for name, blob in blobs.items()} == STAGED, "staged export changed")
    body = declaration(blobs["checker.prog"])
    require(body == declaration(blobs["checker-inlined.prog"]), "source and inlined guards differ")
    return guards(body, json.loads(blobs["checker-table.json"]))


def passes(kind, length):
    """Negate the unsigned abort condition, including wrapping subtraction."""
    require(0 <= length < 1 << 64, "descriptor value is not a qword")
    if kind == "minimum":
        return length >= 256
    if kind == "nonzero":
        return length != 0
    if kind == "cons":
        length = (length - 18) % (1 << 64)
    return length < LIMITS[kind]


def group_code(g):
    """Expected assembly and encoding up to the final signed abort branch."""
    yield "movq $576, %rbx", bytes.fromhex("48c7c340020000")
    disp = struct.pack("<i", g.disp32)
    cell = f"{g.disp32}(%r15)"
    if g.kind == "minimum":
        yield f"cmpq $256, {cell}", bytes.fromhex("4981bf") + disp + struct.pack("<i", 256)
    elif g.kind == "nonzero":
        yield f"cmpq $0, {cell}", bytes.fromhex("4983bf") + disp + b"\x00"
    else:
        limit = LIMITS[g.kind]
        yield "movq $" + str(limit) + ", %rax", b"\x48\xb8" + struct.pack("<Q", limit)
        if g.high:
            yield "movq $1, %rcx", bytes.fromhex("48c7c101000000")
            yield "andq $1, %rcx", bytes.fromhex("4883e101")
            yield f"movq {g.disp32}(%r15,%rcx,8), %rcx", bytes.fromhex("498b8ccf") + disp
        elif g.kind == "cons":
            yield f"movq {cell}, %rcx", bytes.fromhex("498b8f") + disp
        if g.kind == "cons":
            yield "subq $18, %rcx", bytes.fromhex("4883e912")
        if g.high or g.kind == "cons":
            yield "cmpq %rcx, %rax", bytes.fromhex("4839c8")
        else:
            yield f"cmpq {cell}, %rax", bytes.fromhex("493b87") + disp


class Layout(NamedTuple):
    image: bytes
    lines: list
    labels: dict
    rows: list
    successors: dict
    branches: dict


def layout(groups):
    image, lines, labels, rows, successors, branches = bytearray(), [], {}, [], {}, {}

    def emit(text, code):
        lines.append(text)
        successors[len(image)] = len(image) + len(code)
        image.extend(code)

    def label(name):
        labels[name] = CAP + len(image)
        lines.append(name + ":")

    label("ca_f_cap_check")
    emit("subq $8, %rsp", bytes.fromhex("4883ec08"))
    for g in groups:
        start, line = len(image), FIRST_LINE + len(lines)
        code = list(group_code(g))
        for text, raw in code:
            emit(text, raw)
        mnemonic = BRANCH.get(g.kind, "jbe")
        disp = ABORT - (CAP + len(image) + 6)
        branches[len(image)] = ("ca_abort", 4)
        emit(f"{mnemonic} ca_abort", OPCODES[mnemonic] + struct.pack("<i", disp))
        rows.append([start, line, g.kind, g.array, int(g.high), g.disp32, disp, len(code) + 1])
    emit("movq $0, %rax", bytes.fromhex("48c7c000000000"))
    branches[len(image)] = (".Lca_cap_check_0R", 1)
    emit("jmp .Lca_cap_check_0R", b"\xeb\x07")
    label(".Lca_cap_check_0Z")
    emit("movq $0, %rax", bytes.fromhex("48c7c000000000"))
    label(".Lca_cap_check_0R")
    emit("addq $8, %rsp", bytes.fromhex("4883c408"))
    emit("ret", b"\xc3")
    label("ca_f_caps_eq")
    require(len(groups) == 186 and len(image) == END - CAP and len(successors) == 969
            and len(lines) == END_LINE - FIRST_LINE + 1, "wrong function extent")
    return Layout(bytes(image), lines, labels, rows, successors, branches)


def verify(image, lines, symbols, plan):
    require(symbols == SYMBOLS, "wrong function or abort symbol")
    require(lines == plan.lines, "wrong capacity assembly or label")
    require(image == plan.image, "wrong capacity instruction or payload")
    require(sha(image) == IMAGE_SHA, "wrong capacity image digest")
    for name in ("ca_f_cap_check", "ca_f_caps_eq"):
        require(plan.labels[name] == symbols[name], "wrong function boundary")
    targets = {**symbols, **plan.labels}
    at, visited = 0, set()
    while True:
        require(at in plan.successors and at not in visited, "control left the body or repeated")
        visited.add(at)
        after = plan.successors[at]
        if at in plan.branches:
            name, width = plan.branches[at]
            rel = int.from_bytes(image[after-width:after], "little", signed=True)
            target = CAP + after + rel
            require(target == targets[name], f"wrong branch destination at +{at}")
            if name != "ca_abort":
                after = target - CAP
        if image[at] == 0xC3:
            require(after == len(image), "early return")
            break
        at = after
    require(len(visited) == 968 and len(plan.branches) == 187
            and set(plan.successors) - visited == {6603} and set(plan.branches) <= visited,
            "unexpected successful control flow")
    return len(visited)


def check(elf, assembly):
    caller = check_caller(elf, assembly)
    binary, source = elf.read_bytes(), assembly.read_bytes()
    require(sha(binary) == caller["elf_sha256"] and sha(source) == caller["assembly_sha256"],
            "artifact changed during inspection")
    require(caller["instructions"][-1]["target_virtual_address"] == CAP
            and caller["return_address"] == RETURN, "wrong incoming call")
    count = caller["dynamic_relocations_inspected"]
    symbols = check_tables(binary, count, symbols=SYMBOLS, relocation=check_relocation)
    mapping = caller["load_mapping"]
    base = mapping["virtual_address"]
    require(all(base <= a < base + mapping["file_size"] for a in [*symbols.values(), RETURN]),
            "capacity code or branch target outside file-backed executable segment")
    pos = mapping["file_offset"] + CAP - base
    require(pos == FILE_OFFSET, "capacity file offset moved")
    image = binary[pos:pos + END - CAP]
    lines = source.decode("ascii").splitlines()
    require(lines[32830 - 1] == "ca_abort:", "wrong abort label")
    groups = read_guards(assembly.parent / "staged")
    require(all(passes(g.kind, g.abi_size) for g in groups), "ABI length takes an abort branch")
    plan = layout(groups)
    steps = verify(image, lines[FIRST_LINE-1:END_LINE], symbols, plan)
    return {
        "scope": "Finite comparison. Success uses the initial ABI descriptor lengths and the CALL return word.",
        "proof_acceptance": False, "full_port_complete": False,
        "elf_sha256": sha(binary), "assembly_sha256": sha(source), "staged_sha256": STAGED,
        "extractor_sha256": sha(Path(__file__).read_bytes()), "load_mapping": mapping,
        "symbols": symbols, "labels": plan.labels, "image_file_offset": pos,
        "image_virtual_start": CAP, "image_virtual_end_exclusive": END,
        "image_bytes": len(image), "image_sha256": sha(image),
        "source_first_line_one_based": FIRST_LINE, "source_end_label_line_one_based": END_LINE,
        "dynamic_relocations_inspected": count, "dynamic_relocations_in_image": 0,
        "instruction_count": len(plan.successors), "success_steps": steps,
        "success_byte_ranges": [[0, 6603], [6610, 6615]], "return_address_from_stack": RETURN,
        "slot_count": 181, "slot_steps": sum(r[-1] for r in plan.rows[:181]),
        "tail_count": 5, "abort_edges": 186,
        "abort_mnemonics": dict(Counter(BRANCH.get(g.kind, "jbe") for g in groups)),
        "abi_length_qwords": {"array_1_low": 256, "other_word_arrays": 1 << 32},
        "group_fields": FIELDS, "groups": plan.rows,
        "entry_hex": image[:4].hex(), "epilogue_offset": 6594, "epilogue_hex": image[6594:].hex(),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elf", type=Path, required=True)
    parser.add_argument("--assembly", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(check(args.elf, args.assembly), separators=(",", ":")))
