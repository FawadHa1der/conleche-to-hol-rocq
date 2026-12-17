"""Read-only source checks only. This cannot attest Rocq proof success."""
from hashlib import sha256
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[4]
BASE = Path(sys.argv[1] if len(sys.argv) > 1 else ROOT) / "rocq"
HERE = BASE
MODULES = """X64ReaderNumericStep
X64ReaderNumericCut
X64ReaderNumericBytes
X64ProbeNumericBytes
X64ReaderNumericCalls
X64ProbeNumericCall
X64ProbeNumericHead
X64ProbeNumericMiss
X64ReaderNumericFrames
X64ReaderNumericTrace
X64FirstNumericTraversal
X64DriverNumericFirstMiss
X64DriverNumericOrder
X64DriverNumericOrdered""".split()
IMAGES = [
    ("RomNames", "rom_names", 2437428, 37, 166,
     "e0b6d65d00b55f39b8357a420792176d2e63746c838345f522732da9595bab9c",
     [(0, 43), (51, 70)], 14),
    ("RomName", "rom_name", 2436475, 31, 148,
     "e86462735c179e408a6a69f3ee312a3e29b81a24e94c9ad1ba46685e4d1c5656",
     [(0, 79), (125, 148)], 22),
    ("InternNanon", "intern_nanon", 2122744, 62, 305,
     "c2774a5b697221e0e404995a30413c660f785d5796b0469d05d25be3891fa4d7",
     [(0, 63)], 12),
    ("NanonFind", "nanon_find", 2249481, 74, 351,
     "354e1d562f40de16d5293581d22e640cd6ea578900995836ba27d97ecf695c72",
     [(0, 197), (346, 351)], 42),
]
REPORT = "X64AlignedReaderReplyAssumptions"


def need(condition, why):
    if not condition:
        raise ValueError(why)


def original(name):
    return (BASE / (name + ".v")).read_text()


def source(name):
    return (HERE / (name + ".v")).read_text()


def pin(name, variable, size, expected):
    pattern = r"Definition " + variable + r" : list Z := \[([\s\d;]+)\]\."
    literals = re.findall(pattern, original(name))
    need(len(literals) == 1, name + " byte definition")
    data = bytes(int(x) for x in literals[0].split(";"))
    need(len(data) == size and sha256(data).hexdigest() == expected, name + " octets")
    return data


def encoding(name, prefix, kind, count, total):
    rows = re.findall(r"^Lemma " + prefix + r"_(\d+) b : " + kind +
                      r" b (\d+) (\d+)\s+(.+)\.$", original(name), re.M)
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
             or (size == 5 and piece[0] in (0xe8, 0xe9))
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
            # Existing generated checker input modules have no standalone checkout source.
            need(dep in {"AguaCheckerTable", "AguaCheckerInlinedData"} or
                 dep in seen or (dep not in MODULES and (BASE / (dep + ".v")).is_file()),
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
    all_names = group.split("Print Assumptions ")[1].strip().removesuffix(".").split()
    need(group.count("Print Assumptions") == 1 and len(all_names) == len(set(all_names)) == 406
         and all_names[:181] == names, "report ordered query list")
    need(len(names) == len(set(names)) == 181, "public query count")
    imports = re.findall(r"From ConLeche Require Import ([\w\s]+)\.", group)[0].split()
    need(imports[:14] == MODULES, "report import order")
    code = "\n".join(texts)
    focused = original("X64PinNumericBytes")
    transfer, = re.findall(r"Local Lemma transferred[\s\S]*?Qed\.", focused)
    labels = {"ca_error": 1763547, "ca_exhausted": 1763538, "ca_f_rom_name": 2436475,
              "ca_f_intern_nanon": 2122744, "ca_f_nanon_find": 2249481}
    branches = unique = size = 0
    for family, prefix, at, count, length, digest, windows, taken in IMAGES:
        base = family[0].lower() + family[1:]
        ref = "X64" + family + "Bytes"
        image = pin(ref, base + "Bytes", length, digest)
        all_ops = encoding(ref, prefix + "_op", family + "Encoding", count, length)
        ops = {i: (w, op) for i, (w, op) in all_ops.items()
               if any(lo <= i < hi for lo, hi in windows)}
        need(len(ops) == taken and
             sum(w for w,_ in ops.values()) == sum(hi-lo for lo,hi in windows),
             family + " selected instructions")
        signature = (transfer.replace("Lemma transferred", "Lemma " + prefix + "_transferred")
                     .replace("pinOffset", base + "Offset").replace("pinTransfer", base + "Transfer")
                     .replace("pinLabels", base + "Labels"))
        need(code.count(signature) == 1, family + " typed transfer")
        need(str(at)+"+b <= U p < "+str(at+length)+"+b" in code, family + " PC region")
        for terminal in (2125256+71, 1763547, 1763554, 1763538):
            need(not (at <= terminal < at+length), family + " intersects traversal exit")
        rows = re.findall(r"^Lemma " + prefix + r"_code_(\d+) b : " + family +
                          r"Code b (\d+) (\d+) (.+)\.$", code, re.M)
        need([(int(i), int(j), int(w), op) for i, j, w, op in rows] ==
             [(i, i, w, op) for i,(w,op) in ops.items()], family + " instruction matching")
        need([int(i) for i in re.findall(r"exact \(" + prefix + r"_op_(\d+) b\)", code)] ==
             list(ops), family + " local encodings")
        uses = re.findall(r"\b" + prefix + r"_code_(\d+)\b", code)
        need(sorted(map(int, uses)) == sorted(list(ops)*2), family + " paired-step uses")
        targets = dict(labels)
        targets.update({name: at + int(i) for name,i in re.findall(
            r'if String.eqb name "([^"]+)" then ' + base + r'Offset b (\d+)', original(ref))})
        branches += jumps(image, at, ops, code, prefix + "_transferred", targets)
        for i,(w,op) in ops.items():
            if w == 10:
                z = int.from_bytes(image[i+2:i+w], "little")
                need(z > (1 << 63) and "(Imm " + str(z) + ")" in op, family + " MOVABS")
                need("[" + "; ".join("B " + str(v) for v in image[i:i+w]) + "]" in code,
                     family + " MOVABS payload")
        unique += len(ops)
        size += length
    need(unique == 90 and size == 970 and branches == 18, "coverage totals")
    old = original("X64DriverNumericPresize").split("Theorem mapped_presize ",1)[1]
    original_prefix = old.split("Proof.",1)[0].strip().removesuffix(".")
    root = code.split("Theorem mapped_first_miss ",1)[1].split("Proof.",1)[0]
    need(root.startswith(original_prefix.replace("tail i n,", "tail i n reader parent anon x y last,")
                         + " /\\"), "changed external assumptions or prior fields")
    extended = source("X64DriverNumericOrdered").split("Theorem mapped_order ", 1)[1].split("Proof.", 1)[0]
    need(extended.startswith(root.strip().removesuffix(".") + " /\\"),
         "changed reader hypotheses or historical fields")
    need("OrderedComparison b d G target input pins abiBits steps terminal rest y last" in extended
         and "SharedEndpoints b d G input pins abiBits steps terminal rest n tail y last." in extended,
         "ordered endpoint witnesses")
    print("STATIC SOURCE ONLY", len(MODULES), "proof modules,", len(names), "ordered queries")
    print(size, "pinned bytes;", unique, "paired opcodes for 104 steps;", branches,
          "branch/call targets; four disjoint exit checks; retained mapped_presize prefix")
    for mod in MODULES + [REPORT]:
        print(sha256(source(mod).encode()).hexdigest(), mod + ".v")


if __name__ == "__main__":
    main()
