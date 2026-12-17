"""Read-only source checks only. This cannot attest Rocq proof success."""
from hashlib import sha256
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[4]
BASE = Path(sys.argv[1] if len(sys.argv) > 1 else ROOT) / "rocq"
MODULES = """X64PresizeNumericBytes
X64PresizeNumericGroups
X64PresizeNumericRound
X64PresizeNumericGate
X64PresizeNumericWrite
X64PresizeNumericReturn
X64InternNumericBytes
X64InternNumericSteps
X64PresizeNumericFields
X64DriverNumericPresize""".split()
REPORT = "X64AlignedPresizeAssumptions"


def need(condition, why):
    if not condition:
        raise ValueError(why)


def original(name):
    return (BASE / (name + ".v")).read_text()


def source(name):
    return (BASE / (name + ".v")).read_text()


def pin(name, variable, size, expected):
    pattern = r"Definition " + variable + r" : list Z := \[([\s\d;]+)\]\."
    literals = re.findall(pattern, original(name))
    need(len(literals) == 1, name + " byte definition")
    data = bytes(int(x) for x in literals[0].split(";"))
    need(len(data) == size and sha256(data).hexdigest() == expected, name + " octets")
    return data


def encoding(name, prefix, kind, count, total):
    rows = re.findall(r"^Lemma " + prefix + r"_(\d+) b : " + kind +
                      r" b (\d+) (\d+) (.+)\.$", original(name), re.M)
    need(len(rows) == count, name + " count")
    by_offset = {}
    end = 0
    for offset, pos, width, op in rows:
        need(offset == pos and int(offset) == end, name + " offset " + offset)
        by_offset[end] = (int(width), op)
        end += int(width)
    need(end == total, name + " size")
    return by_offset


def jumps(data, at, ops, code, pattern, label_table):
    targets = {}
    for index, (size, op) in ops.items():
        if not any(x in op for x in ("Jump", "Call")):
            continue
        piece = data[index:index+size]
        need((size == 2 and piece[0] in (0x72, 0x75, 0x77, 0xeb))
             or (size == 5 and piece[0] == 0xe8)
             or (size == 6 and piece[0] == 0x0f and piece[1] in (0x82, 0x83, 0x85, 0x87)),
             "unexpected branch family " + op)
        delta = int.from_bytes(piece[-1 if size == 2 else -4:], "little", signed=True)
        label, = re.findall(r'"([^"]+)"', op)
        need(label_table[label] == at + index + size + delta, "target " + op)
        targets[index] = (size, label, delta)
    matches = re.findall(pattern + r' b (\d+) (\d+) [^"\n]*"([^"]+)" \(?(-?\d+)', code)
    checked = {int(i): (int(w), name, int(d)) for i, w, name, d in matches}
    need(len(matches) == len(targets) and checked == targets, "branch arguments " + pattern)
    return len(targets)


def main():
    seen = set()
    texts = []
    names = []
    for mod in MODULES:
        s = source(mod)
        refs = re.findall(r"From ConLeche Require Import ([\w\s]+)\.", s)
        need(len(refs) == 1, mod + " imports")
        for dep in refs[0].split():
            # Two generated dependencies are supplied by the existing ABI plan.
            need(dep in {"AguaCheckerTable", "AguaCheckerInlinedProgram"}
                 or dep in seen or (dep not in MODULES and (BASE / (dep + ".v")).is_file()),
                 mod + " missing or late dependency " + dep)
        need(s.count("Module " + mod + ".") == 1 and s.count("End " + mod + ".") == 1,
             mod + " module name")
        need(s.count("Proof.") == s.count("Qed.") and
             not re.search(r"\b(Axiom|Admit|Admitted|admit|Conjecture|Parameter|Abort)\b", s),
             mod + " source hygiene")
        names.extend("ConLeche." + mod + "." + mod + "." + x for x in
                     re.findall(r"^(?:Lemma|Theorem|Corollary) (\w+)", s, re.M))
        seen.add(mod)
        texts.append(s)
    group = source(REPORT)
    need(group.count("Print Assumptions") == 1 and
         group.split("Print Assumptions ")[1].strip() == "\n  ".join(names) + ".",
         "report ordered query list")
    need(len(names) == len(set(names)) == 73, "public query count")
    need(re.findall(r"From ConLeche Require Import ([\w\s]+)\.", group)[0].split() == MODULES,
         "report import order")
    code = "\n".join(texts)
    focused = (BASE.parent / "verification/cloud/evidence/x64-pin-transfer-focus-v2" /
               "X64PinNumericBytes.v").read_text()
    transfer, = re.findall(r"Local Lemma transferred[\s\S]*?Qed\.", focused)
    for variant, offset, family in (("presize", "presize", "total"),
                                    ("intern", "intern", "intern"),
                                    ("intern_entry", "internEntry", "internEntry")):
        expected = (transfer.replace("Lemma transferred", "Lemma " + variant + "_transferred")
                    .replace("pinOffset", offset + "Offset")
                    .replace("pinTransfer", family + "Transfer")
                    .replace("pinLabels", family + "Labels"))
        need(code.count(expected) == 1, "noncanonical address transfer " + variant)
    body = pin("X64PresizeBodyBytes", "fullPresizeBytes", 804,
               "c4154e0dbcbcdce7c847f62b68f550972a787b3af3bc8ca6af9da8c4823ab229")
    call = pin("X64InternCallBytes", "internCallBytes", 20,
               "65e14d90a5cf7f4ac507dcaa935df558ccece2eb5e66fcdc49453bf942b1a6dd")
    entry = pin("X64InternEntryBytes", "internEntryBytes", 71,
                "cdbf672496fae72bbe65846dfe3edbbfa196baf327a4a31f401659a593918021")
    bops = encoding("X64PresizeOps", "total_op", "TotalEncoding", 186, len(body))
    cops = encoding("X64InternCallBytes", "intern_op", "InternEncoding", 4, len(call))
    eops = encoding("X64InternEntryBytes", "intern_entry_op", "InternEntryEncoding", 13, len(entry))
    offsets = re.findall(r"\bchecked_op \(total_op_(\d+) b\)", code)
    need(sorted(map(int, offsets)) == list(bops), "presize coverage")
    for prefix, kind, ops in (("intern", "Intern", cops), ("intern_entry", "InternEntry", eops)):
        rows = re.findall(r"^Lemma " + prefix + r"_code_(\d+) b : " + kind +
                          r"Code b (\d+) (\d+) (.+)\.$", code, re.M)
        need([(int(i),int(j),int(w),op) for i,j,w,op in rows] ==
             [(i,i,w,op) for i,(w,op) in ops.items()], prefix + " instruction matching")
        need(list(map(int, re.findall(r"checked_code \(" + prefix + r"_op_(\d+) b\)", code)))
             == list(ops), prefix + " coverage")
    labels = {"ca_error": 1763547, "ca_exhausted": 1763538,
              "ca_f_intern_reserved_pins": 2125256, "ca_f_rom_names_to": 2437428}
    labels.update({name: 2382393 + int(idx) for name, idx in re.findall(
        r'if String.eqb name "([^"]+)" then presizeOffset b (\d+)', original("X64PresizeBodyBytes"))})
    nb = jumps(body, 2382393, bops, code, r"(?:total_local_dest|total_transfer)", labels)
    nc = jumps(call, 1844626, cops, code, r"intern_transferred", labels)
    ne = jumps(entry, 2125256, eops, code, r"intern_entry_transferred", labels)
    old = original("X64DriverNumericPins")
    premises = old.split("Theorem mapped_pins ", 1)[1].split("  exists bound", 1)[0]
    need(premises == code.split("Theorem mapped_presize ", 1)[1].split("  exists bound", 1)[0],
         "changed external assumptions")
    print("STATIC SOURCE ONLY", len(MODULES), "proof modules,", len(names), "ordered queries")
    print("895 pinned bytes; 186 + 4 + 13 encodings;", nb + nc + ne,
          "signed branch/call targets; identical mapped_pins premises")
    for mod in MODULES + [REPORT]:
        print(sha256(source(mod).encode()).hexdigest(), mod + ".v")


if __name__ == "__main__":
    main()
