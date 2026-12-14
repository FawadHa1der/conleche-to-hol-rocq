#!/usr/bin/env python3
"""Compare ca_f_nanon_find with staged L, setup stores, checker.s, ELF and Rocq.

Path lengths cover one probe starting at the loop test. They stop at RET,
the loop back edge, ca_error or ca_exhausted. This does not run the function.
"""
import argparse
import json
from pathlib import Path
import re
import struct

from inspect_x64_cap_body import STAGED, table_positions
from inspect_x64_check_mode import check_tables
from inspect_x64_intern_nanon import (
    FIND as START, PUSH as END, READER, check as check_caller, descriptor, setup, verify_block,
)
from inspect_x64_presize import seq
from inspect_x64_setup_guard import require, sha
from inspect_x64_setup_stores import END as STORES, SLOT, TAIL

FIRST_LINE, END_LINE = 139655, 139738
SYMBOLS = {"ca_f_nanon_find": START, "ca_f_nanon_push": END,
           "ca_error": READER["ca_error"], "ca_exhausted": READER["ca_exhausted"]}
TRANSFERS = {"0f83": 4, "0f82": 4, "77": 1, "75": 1, "e9": 4, "eb": 1}
ROCQ = Path(__file__).resolve().parents[2] / "rocq/X64NanonFindBytes.v"
IMAGE_SHA = "354e1d562f40de16d5293581d22e640cd6ea578900995836ba27d97ecf695c72"
MIX = 11400714819323198485


def declaration(raw):
    funcs = [s for s in raw.splitlines() if s.startswith(b"fn ")]
    product = f"(b mul (v 1) (c {MIX}))"
    init = seq(["(set 2 (b add (l64t 34 (v 0) (c 0)) (c 8)))",
                "(set 9 (l64t 34 (v 0) (c 1)))", "(set 8 (b add (v 9) (c 2)))",
                "(set 6 (b mul (l64 1 (c 62)) (v 0)))"],
               f"(set 3 (b mulhi (b xor {product} (b shr {product} (c 32))) (v 2)))")
    slot = seq(["(set 9 (b add (v 8) (b mul (v 3) (c 2))))", "(set 5 (l64t 34 (v 0) (v 9)))",
                "(if (cmp ule (v 5) (v 6)) (ret (c 0) (c 0) (v 3) (v 4)) skip)"],
               "(set 5 (b sub (v 5) (v 6)))")
    hit = ("(if (cmp eq (l64t 34 (v 0) (b add (v 9) (c 1))) (v 7)) "
           "(ret (c 1) (b sub (v 5) (c 1)) (v 3) (v 4)) skip)")
    advance = "(set 3 (b mul (b add (v 3) (c 1)) (w ult (b add (v 3) (c 1)) (v 2))))"
    probe = seq([slot, hit, advance], "(set 4 (b add (v 4) (c 1)))")
    body = seq([init, "(set 7 (c 0))", f"(while (cmp ult (v 4) (v 2)) {probe})"], "abort")
    require(len(funcs) == 1819 and funcs[1052] == ("fn nanon_find 2 10 " + body).encode(),
            "wrong nanon_find declaration")
    return sha(funcs[1052])


def descriptors(table):
    fields = descriptor(table)
    positions = table_positions(table)
    lo, hi = (positions.get((34, tier)) for tier in (False, True))
    mins = dict(table["mins"])
    require((lo, hi) == (67, 68) and (mins.get(68), mins.get(69)) == (2, 2),
            "wrong array 34 headers or tier layout")
    base = 16 + 8 * lo
    length = base + 8 * (table["nb"] + table["nw"])
    tiers = [(base + 8*t, length + 8*t, SLOT * (lo+t), 1 << 32) for t in (0, 1)]
    return fields, tiers


def read_staged(staged):
    blobs = {name: (staged / name).read_bytes() for name in STAGED}
    require({name: sha(raw) for name, raw in blobs.items()} == STAGED, "staged export changed")
    function = declaration(blobs["checker.prog"])
    require(function == declaration(blobs["checker-inlined.prog"]), "find changed during inlining")
    return function, descriptors(json.loads(blobs["checker-table.json"]))


def layout(base, length, bias):
    def indexed(prefix, op, displacement, reg):
        code = prefix + struct.pack("<i", displacement).hex()
        return code, f"{op} {displacement}(%r15,%rsi,8), %{reg}"

    def result(hit, label):
        yield ("488d7bff", "lea -1(%rbx), %rdi") if hit else ("48c7c700000000", "movq $0, %rdi")
        yield "4d89e8", "movq %r13, %r8"
        yield "4d89e1", "movq %r12, %r9"
        yield "48c7c0" + struct.pack("<i", hit).hex(), f"movq ${hit}, %rax"
        yield ("eb" if hit else "e9"), "jmp .Lca_nanon_find_0R"
        yield "eb", "jmp " + label + "X"
        yield "", label + "E:"
        yield "", label + "X:"

    yield "", "ca_f_nanon_find:"
    yield "4883ec58", "subq $88, %rsp"
    yield "4889fe", "movq %rdi, %rsi"
    yield "4883e601", "andq $1, %rsi"
    yield "48893c24", "movq %rdi, (%rsp)"
    yield "49c7c400000000", "movq $0, %r12"
    yield indexed("4d8b94f7", "movq", base, "r10")
    yield "4d8b12", "movq (%r10), %r10"
    yield "4983c208", "addq $8, %r10"
    yield indexed("4d8b9cf7", "movq", base, "r11")
    yield "4d8b5b08", "movq 8(%r11), %r11"
    yield "498d4302", "lea 2(%r11), %rax"
    yield "4889442440", "movq %rax, 64(%rsp)"
    yield "4d8b8f" + struct.pack("<i", bias).hex(), f"movq {bias}(%r15), %r9"
    yield "4c0faf0c24", "imulq (%rsp), %r9"
    for mov, mul, reg in [("48b8", "490fafc0", "rax"), ("49bd", "4d0fafe8", "r13")]:
        yield mov + struct.pack("<Q", MIX).hex(), f"movq ${MIX - (1 << 64)}, %{reg}"
        yield mul, f"imulq %r8, %{reg}"
    yield "49c1ed20", "shrq $32, %r13"
    yield "4c31e8", "xorq %r13, %rax"
    yield "4d89d5", "movq %r10, %r13"
    yield "49f7e5", "mulq %r13"
    yield "4989d5", "movq %rdx, %r13"
    yield "48c7c700000000", "movq $0, %rdi"
    yield "", ".Lca_nanon_find_221H:"
    yield "4d39d4", "cmpq %r10, %r12"
    yield "0f83", "jae .Lca_nanon_find_221X"
    yield "4d89eb", "movq %r13, %r11"
    yield "49d1e3", "shlq $1, %r11"
    yield "4c035c2440", "addq 64(%rsp), %r11"
    yield indexed("4d3b9cf7", "cmpq", length, "r11")
    yield "0f83", "jae ca_error"
    yield indexed("498b9cf7", "movq", base, "rbx")
    yield "4a8b1cdb", "movq (%rbx,%r11,8), %rbx"
    yield "4c39cb", "cmpq %r9, %rbx"
    yield "77", "ja .Lca_nanon_find_22161221E"
    yield from result(0, ".Lca_nanon_find_22161221")
    yield "4c29cb", "subq %r9, %rbx"
    yield "498d4301", "lea 1(%r11), %rax"
    yield indexed("493b84f7", "cmpq", length, "rax")
    yield "0f83", "jae ca_error"
    yield indexed("498b8cf7", "movq", base, "rcx")
    yield "488b04c1", "movq (%rcx,%rax,8), %rax"
    yield "4839f8", "cmpq %rdi, %rax"
    yield "75", "jne .Lca_nanon_find_221621E"
    yield from result(1, ".Lca_nanon_find_221621")
    yield "498d4501", "lea 1(%r13), %rax"
    yield "498d4d01", "lea 1(%r13), %rcx"
    yield "4c39d1", "cmpq %r10, %rcx"
    yield "48c7c100000000", "movq $0, %rcx"
    yield "48c7c201000000", "movq $1, %rdx"
    yield "480f42ca", "cmovb %rdx, %rcx"
    yield "480fafc1", "imulq %rcx, %rax"
    yield "4989c5", "movq %rax, %r13"
    yield "4983c401", "addq $1, %r12"
    yield "4983ee01", "subq $1, %r14"
    yield "0f82", "jb ca_exhausted"
    yield "e9", "jmp .Lca_nanon_find_221H"
    yield "", ".Lca_nanon_find_221X:"
    yield "e9", "jmp ca_error"
    yield "", ".Lca_nanon_find_0Z:"
    for code, reg in [("48c7c0", "rax"), ("48c7c7", "rdi"), ("49c7c0", "r8"), ("49c7c1", "r9")]:
        yield code + "00000000", f"movq $0, %{reg}"
    yield "", ".Lca_nanon_find_0R:"
    yield "4883c458", "addq $88, %rsp"
    yield "c3", "ret"
    yield "", "ca_f_nanon_push:"


def verify(image, lines, symbols, fields):
    require(symbols == SYMBOLS and len(image) == END - START, "wrong search symbols or extent")
    rows, labels = verify_block(image, lines, START, FIRST_LINE, symbols, layout(*fields), TRANSFERS)
    require(len(rows) == 74 and sha(image) == IMAGE_SHA, "wrong search digest or coverage")
    return rows, labels


def probe_paths(rows):
    """Enumerate end points by the set of taken conditional branches."""
    index = {r["image_offset"]: r for r in rows}
    counts = {}
    for case, taken, stop in [
        ("full", {124}, "ca_error"), ("slot_bound", {149}, "ca_error"), ("miss", set(), "ret"),
        ("key_bound", {170, 214}, "ca_error"), ("hit", {170}, "ret"),
        ("collision", {170, 235}, "loop"), ("exhausted", {170, 235, 302}, "ca_exhausted"),
    ]:
        pc, seen = 121, set()
        while pc in index and pc not in seen:
            seen.add(pc)
            row = index[pc]
            op = row["assembly"].split()[0]
            if op == "ret":
                break
            if op == "jmp" or pc in taken:
                pc = row["target_virtual_address"] - START
            else:
                pc = row["next_image_offset"]
        if stop == "ret":
            require(pc == 350, "expected return")
        else:
            require(pc == (121 if stop == "loop" else SYMBOLS[stop] - START), "wrong probe exit")
        require(taken <= seen, "missing branch")
        counts[case] = len(seen)
    return counts


def check_relocation(address):
    require(address + 8 <= START or address >= END, "relocation overlaps nanon_find")


def check_rocq(source, image, rows):
    lists = re.findall(r"^Definition nanonFindBytes : list Z :=\s*\[([\d;\s]+)\]\.", source, re.M)
    require(len(lists) == 1 and bytes(map(int, lists[0].split(";"))) == image,
            "wrong Rocq nanonFindBytes")
    ops = re.findall(r"^Lemma nanon_find_op_(\d+) b : NanonFindEncoding b (\d+) (\d+)\s+([^\n]+)\.$",
                     source, re.M)
    require(len(ops) == len(rows), "wrong Rocq instruction count")
    conditions = {"ja": "JumpIf CA", "jne": "JumpIf CNE", "jae": "JumpIf CAE",
                  "jb": "JumpIf CB", "jmp": "Jump"}
    for (name, at, size, term), row in zip(ops, rows, strict=True):
        require(name == at and int(at) == row["image_offset"] and
                int(at) + int(size) == row["next_image_offset"], "wrong Rocq boundary")
        if "target_label" in row:
            op = conditions[row["assembly"].split()[0]]
            label = row["target_label"]
            require(term == f'({op} "{label}")', "wrong Rocq transfer")
            if label.startswith("."):
                offset = row["target_virtual_address"] - START
                require(f'String.eqb name "{label}" then nanonFindOffset b {offset}\n' in source,
                        "wrong Rocq local label")


def check(elf, assembly):
    prior = check_caller(elf, assembly)
    binary, source = elf.read_bytes(), assembly.read_bytes()
    require(sha(binary) == prior["elf_sha256"] and sha(source) == prior["assembly_sha256"],
            "wrong interner artifacts")
    calls = [r for r in prior["instructions"] if r.get("target_virtual_address") == START]
    require([r["image_offset"] for r in calls] == [58, 144], "wrong find calls")
    count = prior["dynamic_relocations_inspected"]
    symbols = check_tables(binary, count, symbols=SYMBOLS, relocation=check_relocation)
    mapping = prior["load_mapping"]
    base = mapping["virtual_address"]
    require(all(base <= a < base + mapping["file_size"] for a in [*symbols.values(), STORES, TAIL]),
            "search or target outside executable PT_LOAD")
    delta = mapping["file_offset"] - base
    require(delta + START == 0x224309, "wrong search file offset")
    function, (table, tiers) = read_staged(assembly.parent / "staged")
    require(function == prior["function_sha256"][1052], "caller names a different search")
    lines = source.decode("ascii").splitlines()
    init = lines[lines.index("ca_setup:"):lines.index("ca_abi_decline:")]
    for fields in [table, *tiers]:
        setup(binary[delta + STORES:delta + TAIL], init, fields)
    bias = table[2] + 8 * 62
    image = binary[delta + START:delta + END]
    fields = (*tiers[0][:2], bias)
    rows, labels = verify(image, lines[FIRST_LINE-1:END_LINE], symbols, fields)
    rocq = ROCQ.read_bytes()
    check_rocq(rocq.decode(), image, rows)
    return {
        "scope": "Finite comparison. Probe counts exclude the 24-instruction entry.",
        "proof_acceptance": False, "full_port_complete": False,
        "elf_sha256": sha(binary), "assembly_sha256": sha(source), "staged_sha256": STAGED,
        "extractor_sha256": sha(Path(__file__).read_bytes()), "rocq_source_sha256": sha(rocq),
        "function_index": 1052, "function_sha256": function, "symbols": symbols, "labels": labels,
        "load_mapping": mapping, "image_file_offset": delta + START,
        "image_virtual_start": START, "image_virtual_end_exclusive": END,
        "image_bytes": len(image), "image_hex": image.hex(), "image_sha256": sha(image),
        "dynamic_relocations_inspected": count, "dynamic_relocations_in_image": 0,
        "multiplier": MIX, "tier_descriptors": tiers, "bias_disp": bias,
        "instructions": rows, "entry_steps": sum(r["image_offset"] < 121 for r in rows),
        "probe_steps": probe_paths(rows),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elf", type=Path, required=True)
    parser.add_argument("--assembly", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(check(args.elf, args.assembly), indent=2))
