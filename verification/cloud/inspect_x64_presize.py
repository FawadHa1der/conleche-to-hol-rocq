#!/usr/bin/env python3
"""Compare ca_f_presize_tables through RET with staged L, checker.s and the ELF.

Reconstruct the three rounding and conditional store groups, including both
SIB displacement sizes and every local or external branch. The caller supplies
the return address. This finite comparison does not execute the function.
"""
import argparse
import json
from pathlib import Path
import struct
from typing import NamedTuple

from inspect_x64_cap_body import STAGED, table_positions
from inspect_x64_check_mode import check_tables
from inspect_x64_pin_loop import END as RETURN, LAST_LINE as CALL_LINE, SYMBOLS as CALL, check as check_pin
from inspect_x64_setup_guard import require, sha
from inspect_x64_setup_stores import END as STORES, SLOT, TAIL, encoding

START, END, FILE_OFFSET = CALL["ca_f_presize_tables"], 0x245D5D, 0x244A39
FIRST_LINE, END_LINE = 168878, 169073
RETURN_CODE = bytes.fromhex("4889442410")
SYMBOLS = {"ca_f_presize_tables": START, "ca_f_proj_a": END, "ca_error": CALL["ca_error"]}
IMAGE_SHA = "c4154e0dbcbcdce7c847f62b68f550972a787b3af3bc8ca6af9da8c4823ab229"
PREFIX_SHA = "d26e3dd9981ea4c29a7b6cfeecc3be79bf5ce728bf99e1dfb20781e26d0c3a42"
PREFIX_SIZE, PREFIX_STEPS = 83, 23
SHIFTS = (1, 2, 4, 8, 16, 32)
# helper, low-tier array, input length shift, local branch stem
GROUPS = (("app", 5, 6, "21221"), ("lam", 28, 9, "2221221"), ("forall", 30, 10, "222221221"))
LIMIT = 1 << 60


def seq(nodes, tail):
    return "".join(f"(seq {node} " for node in nodes) + tail + ")" * len(nodes)


def rounding(i, inline):
    j = i + 1
    nodes = [f"(set {j} (b sub (v {i}) (c 1)))"]
    nodes.extend(f"(set {j} (b or (v {j}) (b shr (v {j}) (c {s}))))" for s in SHIFTS)
    result = f"(b add (v {j}) (c 1))"
    return seq(nodes, f"(seq (set 0 {result}) skip)" if inline else f"(ret {result})")


def guard(a, i):
    v = f"(v {i})"
    return (f"(if (and (cmp eq (b and {v} (c 7)) (c 0)) (and (cmp ule (c 8) {v}) "
            f"(and (cmp ule {v} (c {LIMIT})) (and (cmp ule (b add (b mul {v} (c 2)) "
            f"(c 2)) (n64t {a} (c 0))) (cmp eq (l64t {a} (c 0) (c 0)) (c 0)))))) "
            f"(s64t {a} (c 0) (c 0) (b sub {v} (c 8))) skip)")


def declarations(raw, inline):
    rows = [s for s in raw.decode("ascii").splitlines() if s.startswith("fn ")]
    require(len(rows) == 1819 and rows[1327].startswith("fn proj_a "), "wrong function order")
    require(rows[1316] == "fn pow2_at_least 1 2 " + rounding(0, False), "wrong rounding helper")
    nodes = []
    for idx, (name, a, s, _) in zip((31, 883, 525), GROUPS):
        helper = f"{name}_presize"
        require(rows[idx] == f"fn {helper} 1 1 (seq {guard(a, 0)} (ret (c 0)))",
                f"wrong {helper} helper")
        arg = f"(b shr (n8 243) (c {s}))"
        if inline:
            nodes += [seq(["skip", f"(seq (set 2 {arg}) skip)"], rounding(2, True)),
                      seq(["skip", "(seq (set 2 (v 0)) skip)", guard(a, 2)], "(seq (set 1 (c 0)) skip)")]
        else:
            nodes += [f"(call (0) pow2_at_least ({arg}))", f"(call (1) {helper} ((v 0)))"]
    require(rows[1326] == f"fn presize_tables 0 {4 if inline else 2} " + seq(nodes, "(ret (c 0))"),
            "wrong presize_tables body")


class Group(NamedTuple):
    name: str
    array: int
    shift: int
    stem: str
    base: int
    length: int


def descriptors(table):
    positions = table_positions(table)
    length_start = 16 + 8 * (table["nb"] + table["nw"])
    groups = []
    for name, array, shift, stem in GROUPS:
        p = positions.get((array, False))
        require(p is not None and positions.get((array, True)) == p + 1, "wrong tier layout")
        groups.append(Group(name, array, shift, stem, 16 + 8*p, length_start + 8*p))
    # The first byte array is input (243), whose length is the first length word.
    require(table["arrAt"][0] == [243, False] and length_start == 1480, "wrong input descriptor")
    return length_start, groups


def read_staged(staged):
    blobs = {name: (staged / name).read_bytes() for name in STAGED}
    require({name: sha(b) for name, b in blobs.items()} == STAGED, "staged export changed")
    declarations(blobs["checker.prog"], False)
    declarations(blobs["checker-inlined.prog"], True)
    return descriptors(json.loads(blobs["checker-table.json"]))


def setup(stores, lines, input_length, groups):
    fields = [(input_length, "reg", "rsi")]
    for g in groups:
        fields += [(g.base, "addr", SLOT * ((g.base - 16) // 8)), (g.length, "imm", 1 << 32)]
    for offset, kind, value in fields:
        steps = encoding(offset, kind, value)[1]
        last = steps[-1][0]
        require(lines.count(last) == 1, f"missing setup store at {offset}")
        end = lines.index(last) + 1
        require(lines[end-len(steps):end] == [s for s, _ in steps] and
                stores.count(b"".join(code for _, code in steps)) == 1,
                f"wrong descriptor setup at {offset}")


def little(n):
    return struct.pack("<i", n).hex()


def group_code(input_length, g):
    """Instruction encoding and checker.s text. Relative offsets are filled after layout."""
    stem = ".Lca_presize_tables_" + g.stem
    length = f"{g.length}(%r15,%rcx,8)"
    base = f"{g.base}(%r15,%rcx,8)"
    low = g.base < 128
    disp = bytes([g.base]).hex() if low else little(g.base)
    tier = [("48c7c100000000", "movq $0, %rcx"), ("4883e101", "andq $1, %rcx")]
    yield "4d8ba7" + little(input_length), f"movq {input_length}(%r15), %r12"
    yield f"49c1ec{g.shift:02x}", f"shrq ${g.shift}, %r12"
    yield "4d8d6c24ff", "lea -1(%r12), %r13"
    for s in SHIFTS:
        yield "4c89e8", "movq %r13, %rax"
        yield ("48d1e8" if s == 1 else f"48c1e8{s:02x}"), f"shrq ${s}, %rax"
        yield "4909c5", "orq %rax, %r13"
    yield "498d5d01", "lea 1(%r13), %rbx"
    yield from [
        ("4989dc", "movq %rbx, %r12"),
        ("4c89e0", "movq %r12, %rax"),
        ("4883e007", "andq $7, %rax"),
        ("4883f800", "cmpq $0, %rax"),
        ("0f85", f"jne {stem}E"),
        ("4983fc08", "cmpq $8, %r12"),
        ("0f82", f"jb {stem}E"),
        ("48b8" + struct.pack("<Q", LIMIT).hex(), f"movq ${LIMIT}, %rax"),
        ("4c39e0", "cmpq %r12, %rax"),
        ("72" if low else "0f82", f"jb {stem}E"),
        ("4c89e0", "movq %r12, %rax"),
        ("48d1e0", "shlq $1, %rax"),
        ("4883c002", "addq $2, %rax"),
        *tier,
        ("498b8ccf" + little(g.length), f"movq {length}, %rcx"),
        ("4839c8", "cmpq %rcx, %rax"),
        ("77", f"ja {stem}E"),
        *tier,
        (("498b44cf" if low else "498b84cf") + disp, f"movq {base}, %rax"),
        ("488b00", "movq (%rax), %rax"),
        ("4883f800", "cmpq $0, %rax"),
        ("75", f"jne {stem}E"),
        ("48c7c000000000", "movq $0, %rax"),
        ("4889442420", "movq %rax, 32(%rsp)"),
        ("4c89e0", "movq %r12, %rax"),
        ("4883e808", "subq $8, %rax"),
        ("4889c2", "movq %rax, %rdx"),
        ("488b442420", "movq 32(%rsp), %rax"),
        *tier,
        ("493b84cf" + little(g.length), f"cmpq {length}, %rax"),
        ("0f83", "jae ca_error"),
        (("498b4ccf" if low else "498b8ccf") + disp, f"movq {base}, %rcx"),
        ("488914c1", "movq %rdx, (%rcx,%rax,8)"),
        ("eb", f"jmp {stem}X"),
        ("", stem + "E:"),
        ("", stem + "X:"),
        ("48c7c600000000", "movq $0, %rsi"),
    ]


def body(input_length, groups):
    yield "", "ca_f_presize_tables:"
    yield "4883ec28", "subq $40, %rsp"
    for g in groups:
        yield from group_code(input_length, g)
    yield from [
        ("48c7c000000000", "movq $0, %rax"),
        ("eb", "jmp .Lca_presize_tables_0R"),
        ("", ".Lca_presize_tables_0Z:"),
        ("48c7c000000000", "movq $0, %rax"),
        ("", ".Lca_presize_tables_0R:"),
        ("4883c428", "addq $40, %rsp"),
        ("c3", "ret"),
        ("", "ca_f_proj_a:"),
    ]


class Layout(NamedTuple):
    image: bytes
    lines: list
    labels: dict
    rows: list


def layout(input_length, groups):
    image, lines, labels, rows = bytearray(), [], {}, []
    for i, (code, source) in enumerate(body(input_length, groups), FIRST_LINE):
        lines.append(source)
        if not code:
            labels[source[:-1]] = START + len(image)
            continue
        row = {"image_offset": len(image), "source_line": i, "assembly": source}
        image.extend(bytes.fromhex(code))
        if source.startswith("j"):
            width = 4 if code.startswith("0f") else 1
            row.update(width=width, target_label=source.split()[1])
            image.extend(bytes(width))
        row["next_image_offset"] = len(image)
        rows.append(row)
    targets = {**SYMBOLS, **labels}
    for row in rows:
        at, after = row["image_offset"], row["next_image_offset"]
        if "width" in row:
            target, width = targets[row["target_label"]], row["width"]
            rel = target - (START + after)
            image[after-width:after] = rel.to_bytes(width, "little", signed=True)
            row.update(displacement=rel, target_virtual_address=target)
        row["bytes_hex"] = image[at:after].hex()
    return Layout(bytes(image), lines, labels, rows)


def check_relocation(address):
    require(address + 8 <= START or address >= END, "relocation overlaps presize_tables")
    require(address + 8 <= RETURN or address >= RETURN + len(RETURN_CODE),
            "relocation overlaps presize_tables return site")


def verify(image, lines, symbols, plan):
    require(symbols == SYMBOLS and plan.labels["ca_f_presize_tables"] == START and
            plan.labels["ca_f_proj_a"] == END, "wrong presize_tables symbols")
    require(lines == plan.lines and len(lines) == END_LINE - FIRST_LINE + 1, "wrong presize assembly")
    require(len(image) == END - START and image == plan.image, "wrong presize bytes")
    require(sha(image) == IMAGE_SHA and sha(image[:PREFIX_SIZE]) == PREFIX_SHA, "wrong presize digest")
    rows = plan.rows
    require(rows[PREFIX_STEPS]["image_offset"] == PREFIX_SIZE and
            rows[PREFIX_STEPS]["assembly"] == "movq %rbx, %r12", "wrong arithmetic boundary")
    offsets = {START + r["image_offset"] for r in rows}
    branches = [r for r in rows if "width" in r]
    for row in branches:
        after, width = row["next_image_offset"], row["width"]
        rel = int.from_bytes(image[after-width:after], "little", signed=True)
        target = START + after + rel
        require(target == row["target_virtual_address"] and
                (target in offsets or target == symbols["ca_error"]), "wrong signed branch target")
    require(len(rows) == 186 and len(branches) == 22 and rows[-1]["assembly"] == "ret",
            "wrong instruction coverage")
    return branches


def check(elf, assembly):
    caller = check_pin(elf, assembly)
    binary, source = elf.read_bytes(), assembly.read_bytes()
    require(sha(binary) == caller["elf_sha256"] and sha(source) == caller["assembly_sha256"],
            "artifact changed during inspection")
    call = caller["instructions"][-1]
    require(call["target_virtual_address"] == START and
            caller["image_virtual_start"] + call["next_image_offset"] == RETURN, "wrong caller")
    count = caller["dynamic_relocations_inspected"]
    symbols = check_tables(binary, count, symbols=SYMBOLS, relocation=check_relocation)
    mapping = caller["load_mapping"]
    base = mapping["virtual_address"]
    require(all(base <= a < base + mapping["file_size"]
                for a in [*symbols.values(), RETURN + len(RETURN_CODE) - 1, STORES]),
            "code outside executable PT_LOAD")
    delta = mapping["file_offset"] - base
    require(delta + START == FILE_OFFSET, "wrong presize file offset")
    image = binary[FILE_OFFSET:delta + END]
    lines = source.decode("ascii").splitlines()
    require(lines[CALL_LINE] == "movq %rax, 16(%rsp)" and binary.startswith(RETURN_CODE, delta + RETURN),
            "wrong presize return site")
    length, groups = read_staged(assembly.parent / "staged")
    setup(binary[delta + STORES:delta + TAIL],
          lines[lines.index("ca_setup:"):lines.index("ca_abi_decline:")], length, groups)
    plan = layout(length, groups)
    branches = verify(image, lines[FIRST_LINE-1:END_LINE], symbols, plan)
    return {
        "scope": "Finite function and CALL return-site comparison through RET. No runtime claim.",
        "proof_acceptance": False, "full_port_complete": False,
        "elf_sha256": sha(binary), "assembly_sha256": sha(source), "staged_sha256": STAGED,
        "extractor_sha256": sha(Path(__file__).read_bytes()), "load_mapping": mapping,
        "symbols": symbols, "labels": plan.labels, "image_file_offset": FILE_OFFSET,
        "image_virtual_start": START, "image_virtual_end_exclusive": END,
        "image_bytes": len(image), "image_sha256": sha(image), "image_hex": image.hex(),
        "source_first_line_one_based": FIRST_LINE, "source_end_label_line_one_based": END_LINE,
        "dynamic_relocations_inspected": count, "dynamic_relocations_in_image": 0,
        "input_array": 243, "input_length_disp": length, "shifts": SHIFTS,
        "groups": [g._asdict() for g in groups], "instruction_count": len(plan.rows),
        "prefix_bytes": PREFIX_SIZE, "prefix_sha256": sha(image[:PREFIX_SIZE]),
        "prefix_steps": PREFIX_STEPS, "prefix_instructions": plan.rows[:PREFIX_STEPS],
        "branches": branches, "ret_offset": plan.rows[-1]["image_offset"],
        "return_address_from_stack": RETURN, "return_site_hex": RETURN_CODE.hex(),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elf", type=Path, required=True)
    parser.add_argument("--assembly", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(check(args.elf, args.assembly), indent=2))
