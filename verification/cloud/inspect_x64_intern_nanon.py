#!/usr/bin/env python3
"""Compare the complete intern_nanon wrapper with both staged sources, checker.s and the pinned ELF.

The finite paths follow successful stack and fuel guards and assume
each selected find/push call returns. They exclude callee instructions.
"""
import argparse
import json
from pathlib import Path
import re
import struct

from inspect_x64_cap_body import STAGED, table_positions
from inspect_x64_check_mode import check_tables
from inspect_x64_presize import seq
from inspect_x64_rom_name import ANON as START, SYMBOLS as READER, check as check_reader
from inspect_x64_setup_guard import require, sha
from inspect_x64_setup_stores import END as STORES, TAIL, encoding

FIRST_LINE, END_LINE = 111117, 111188
END, FIND, PUSH = 0x206529, 0x225309, 0x225468
SYMBOLS = {"ca_f_intern_nanon": START, "ca_f_intern_nnum": END,
           "ca_f_nanon_find": FIND, "ca_f_nanon_push": PUSH, "ca_exhausted": READER["ca_exhausted"]}
ROCQ = Path(__file__).resolve().parents[2] / "rocq/X64InternNanonBytes.v"
IMAGE_SHA = "c2774a5b697221e0e404995a30413c660f785d5796b0469d05d25be3891fa4d7"
SEED, HIGH = 14695981039346656037, 1 << 31
TRANSFERS = {"0f82": 4, "74": 1, "e8": 4, "e9": 4, "eb": 1}


def declaration(raw):
    def result(tier):
        return f"(ret (b add (c {tier * HIGH}) (v 3)))"

    def find(tier):
        return [f"(call (2 3 4 5) nanon_find ((c {tier}) (v 0)))",
                f"(if (cmp ne (v 2) (c 0)) {result(tier)} skip)"]

    def push(tier):
        return seq([f"(call (3) nanon_push ((c {tier}) (v 4)))"], result(tier))

    second = seq(find(1), push(1))
    body = seq([f"(set 0 (c {SEED}))", *find(0),
                f"(if (cmp ne (l64 1 (c 1)) (c 0)) {second} skip)"], push(0))
    functions = [s for s in raw.splitlines() if s.startswith(b"fn ")]
    require(len(functions) == 1819 and functions[824] == ("fn intern_nanon 0 6 " + body).encode(),
            "wrong anonymous interner declaration")
    require(functions[1052].startswith(b"fn nanon_find 2 10 ") and
            functions[1053].startswith(b"fn nanon_push 2 25 "), "wrong find or push signature")
    return {i: sha(functions[i]) for i in (824, 1052, 1053)}


def descriptor(table):
    # l64 array 1, word 1 is a direct table-relative access.
    p = table_positions(table)[1, False]
    array, offset = table["tbl"]
    size = dict(table["mins"]).get(2 * array)
    require(array == 1 and size == 256 and p == 182, "wrong table-relative array")
    base = 16 + 8 * p
    length = base + 8 * (table["nb"] + table["nw"])
    return base, length, offset, size


def read_staged(staged):
    blobs = {name: (staged / name).read_bytes() for name in STAGED}
    require({name: sha(raw) for name, raw in blobs.items()} == STAGED, "staged export changed")
    functions = declaration(blobs["checker.prog"])
    require(functions == declaration(blobs["checker-inlined.prog"]), "interner or callees changed")
    return functions, descriptor(json.loads(blobs["checker-table.json"]))


def setup(image, lines, fields):
    base, length, offset, size = fields
    for disp, kind, value in [(base, "addr", offset), (length, "imm", size)]:
        steps = encoding(disp, kind, value)[1]
        last = steps[-1][0]
        require(lines.count(last) == 1, f"missing setup store at {disp}")
        end = lines.index(last) + 1
        require(lines[end-len(steps):end] == [s for s, _ in steps] and
                image.count(b"".join(code for _, code in steps)) == 1, f"wrong setup at {disp}")


def layout(flag):
    """Expand the two tier-specific instances of each call and result block."""
    def call(tier, target):
        yield "48c7c7" + struct.pack("<i", tier).hex(), f"movq ${tier}, %rdi"
        yield ("4c8b0424", "movq (%rsp), %r8") if target == "find" else ("4c8b442420", "movq 32(%rsp), %r8")
        yield "4983ee01", "subq $1, %r14"
        yield "0f82", "jb ca_exhausted"
        yield "e8", f"call ca_f_nanon_{target}"

    def result(tier, jump):
        yield ("48b8" + struct.pack("<Q", HIGH).hex(), f"movq ${HIGH}, %rax") if tier else (
            "48c7c000000000", "movq $0, %rax")
        yield "4803442418", "addq 24(%rsp), %rax"
        yield jump, "jmp .Lca_intern_nanon_0R"

    def find(tier, label):
        yield from call(tier, "find")
        yield "4889442410", "movq %rax, 16(%rsp)"
        yield "48897c2418", "movq %rdi, 24(%rsp)"
        yield "4c89442420", "movq %r8, 32(%rsp)"
        yield "4c894c2428", "movq %r9, 40(%rsp)"
        yield "48837c241000", "cmpq $0, 16(%rsp)"
        yield "74", "je " + label + "E"
        yield from result(tier, "eb" if tier else "e9")
        yield "eb", "jmp " + label + "X"
        yield "", label + "E:"
        yield "", label + "X:"

    def push(tier):
        yield from call(tier, "push")
        yield "4889442418", "movq %rax, 24(%rsp)"
        yield from result(tier, "eb")

    yield "", "ca_f_intern_nanon:"
    yield "4889e0", "movq %rsp, %rax"
    yield "492b4708", "subq 8(%r15), %rax"
    yield "483d10010000", "cmpq $272, %rax"
    yield "0f82", "jb ca_exhausted"
    yield "4883ec30", "subq $48, %rsp"
    yield "48b8" + struct.pack("<Q", SEED).hex(), f"movq ${SEED - (1 << 64)}, %rax"
    yield "48890424", "movq %rax, (%rsp)"
    yield from find(0, ".Lca_intern_nanon_221")
    yield "498b87" + struct.pack("<i", flag).hex(), f"movq {flag}(%r15), %rax"
    yield "4883f800", "cmpq $0, %rax"
    yield "74", "je .Lca_intern_nanon_2221E"
    yield from find(1, ".Lca_intern_nanon_2221421")
    yield from push(1)
    yield "eb", "jmp .Lca_intern_nanon_2221X"
    yield "", ".Lca_intern_nanon_2221E:"
    yield "", ".Lca_intern_nanon_2221X:"
    yield from push(0)
    yield "", ".Lca_intern_nanon_0Z:"
    yield "48c7c000000000", "movq $0, %rax"
    yield "", ".Lca_intern_nanon_0R:"
    yield "4883c430", "addq $48, %rsp"
    yield "c3", "ret"
    yield "", "ca_f_intern_nnum:"


def verify_block(image, lines, start, first, symbols, plan, transfers):
    """Resolve local labels by byte position, then check signed relative transfers.

    Equal displacement bytes at different instruction addresses may select
    different labels. Each branch therefore uses its own fallthrough PC.
    """
    rows, labels, cursor = [], {}, 0
    for line, (actual, (opcode, source)) in enumerate(zip(lines, plan, strict=True), first):
        require(source == actual, f"wrong assembly at line {line}")
        if not opcode:
            name = source.removesuffix(":")
            require(source.endswith(":") and name not in labels, "bad local label")
            labels[name] = start + cursor
            require(symbols.get(name, labels[name]) == labels[name], "wrong label address")
            continue
        at, code = cursor, bytes.fromhex(opcode)
        require(image.startswith(code, at), f"wrong opcode or operand at +{at}")
        cursor += len(code)
        row = {"image_offset": at, "source_line": line, "assembly": source}
        if opcode in transfers:
            width = transfers[opcode]
            require(cursor + width <= len(image), "incomplete transfer")
            disp = int.from_bytes(image[cursor:cursor+width], "little", signed=True)
            cursor += width
            row.update(displacement=disp, target_label=source.split()[1],
                       target_virtual_address=start + cursor + disp)
        row.update(bytes_hex=image[at:cursor].hex(), next_image_offset=cursor)
        rows.append(row)
    require(cursor == len(image), "extra trailing bytes")
    targets = {**symbols, **labels}
    for row in rows:
        if "target_label" in row:
            require(row["target_virtual_address"] == targets.get(row["target_label"]),
                    f"wrong signed target at +{row['image_offset']}")
    return rows, labels


def verify(image, lines, symbols, flag):
    require(symbols == SYMBOLS and len(image) == END - START, "wrong interner symbols or extent")
    rows, labels = verify_block(image, lines, START, FIRST_LINE, symbols, layout(flag), TRANSFERS)
    require(len(rows) == 62 and sha(image) == IMAGE_SHA, "wrong interner digest or coverage")
    return rows, labels


def paths(rows):
    """Walk the four successful cases. JE is taken on a miss or a zero tier flag."""
    index = {r["image_offset"]: r for r in rows}
    paths = {}
    for case, choices in [("low_hit", [False]), ("low_push", [True, True]),
                          ("high_hit", [True, False, False]), ("high_push", [True, False, True])]:
        pc, seen, calls = 0, set(), []
        while pc in index and pc not in seen:
            seen.add(pc)
            row = index[pc]
            op = row["assembly"].split()[0]
            if op == "ret":
                break
            if op == "call":
                calls.append(pc)
            if op == "je":
                require(choices, "unexpected tier or hit test")
            taken = op == "jmp" or (op == "je" and choices.pop(0))
            pc = row["target_virtual_address"] - START if taken else row["next_image_offset"]
        else:
            raise ValueError("invalid interner path")
        require(not choices, "missing tier or hit test")
        paths[case] = {"wrapper_steps": len(seen), "call_offsets": calls}
    return paths


def check_relocation(address):
    require(address + 8 <= START or address >= END, "relocation overlaps intern_nanon")


def check_rocq(source, image):
    lists = re.findall(r"^Definition internNanonBytes : list Z :=\s*\[([\d;\s]+)\]\.", source, re.M)
    require(len(lists) == 1 and bytes(map(int, lists[0].split(";"))) == image,
            "wrong Rocq internNanonBytes")
    for name, pc in [("nanonFindPC", FIND), ("nanonPushPC", PUSH)]:
        require(f"Definition {name} b := W (b + {pc})." in source, f"wrong Rocq {name}")


def check(elf, assembly):
    prior = check_reader(elf, assembly)
    binary, source = elf.read_bytes(), assembly.read_bytes()
    require(sha(binary) == prior["elf_sha256"] and sha(source) == prior["assembly_sha256"]
            and prior["instructions"][16]["target_virtual_address"] == START, "wrong reader caller")
    count = prior["dynamic_relocations_inspected"]
    symbols = check_tables(binary, count, symbols=SYMBOLS, relocation=check_relocation)
    mapping = prior["load_mapping"]
    base = mapping["virtual_address"]
    require(all(base <= a < base + mapping["file_size"] for a in [*symbols.values(), STORES, TAIL]),
            "interner or target outside executable PT_LOAD")
    delta = mapping["file_offset"] - base
    require(delta + START == 0x2053F8, "wrong interner file offset")
    functions, fields = read_staged(assembly.parent / "staged")
    require(prior["anon_sha256"] == functions[824], "caller names a different interner")
    lines = source.decode("ascii").splitlines()
    require(lines[139655-1] == "ca_f_nanon_find:" and lines[139738-1] == "ca_f_nanon_push:",
            "missing find or push label")
    setup(binary[delta + STORES:delta + TAIL], lines[lines.index("ca_setup:"):lines.index("ca_abi_decline:")], fields)
    flag = fields[2] + 8
    image = binary[delta + START:delta + END]
    rows, labels = verify(image, lines[FIRST_LINE-1:END_LINE], symbols, flag)
    rocq = ROCQ.read_bytes()
    check_rocq(rocq.decode(), image)
    return {
        "scope": "Finite wrapper comparison. Counts exclude execution of find and push.",
        "proof_acceptance": False, "full_port_complete": False,
        "elf_sha256": sha(binary), "assembly_sha256": sha(source), "staged_sha256": STAGED,
        "extractor_sha256": sha(Path(__file__).read_bytes()), "rocq_source_sha256": sha(rocq),
        "function_index": 824, "find_index": 1052, "push_index": 1053, "function_sha256": functions,
        "symbols": symbols, "labels": labels, "load_mapping": mapping, "image_file_offset": delta + START,
        "image_virtual_start": START, "image_virtual_end_exclusive": END,
        "image_bytes": len(image), "image_hex": image.hex(), "image_sha256": sha(image),
        "dynamic_relocations_inspected": count, "dynamic_relocations_in_image": 0,
        "seed": SEED, "tier_flag_disp": flag, "high_tier_offset": HIGH,
        "instructions": rows, "paths": paths(rows),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elf", type=Path, required=True)
    parser.add_argument("--assembly", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(check(args.elf, args.assembly), indent=2))
