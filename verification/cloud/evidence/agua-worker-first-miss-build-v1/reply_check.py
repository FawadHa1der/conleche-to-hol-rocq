"""Read-only source checks only. This cannot attest Rocq proof success."""
from hashlib import sha256
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[4]
BASE = Path(sys.argv[1] if len(sys.argv) > 1 else ROOT) / "rocq"
HERE = BASE
MODULES = """X64ReplyRows
X64ReplyResult
X64ReplyStatus
X64ReplyFinish
X64ReplyRoute
X64ReplyDone
X64ReplyFrame
X64ReplyChoice
X64ReplyContinuation
X64ReplyMapped""".split()
REPORT = "X64AlignedReaderReplyAssumptions"


def need(condition, why):
    if not condition:
        raise ValueError(why)


def original(name):
    return (BASE / (name + ".v")).read_text()


def source(name):
    return (HERE / (name + ".v")).read_text()


GROUPS = Path("/workspace/.proof-native/checker-byte-groups-v1")
SHA = {
    4: "ec9c17ab0fc21e7f98c9d749320649d2e0de63d47c52fa40c679c04be951dc18",
    6: "34350425ca8b3f807b31c2912b8a4cbeb0bfa6c02774e64fa09ed3bc15dc07ad",
}


def words(a):
    return bytes(map(int, re.findall(r"\d+", a)))


def extract(block, start, end, lo, hi, name, code):
    group = block // 10
    raw = (GROUPS / f"X64CheckerGroup{group:03}.v").read_bytes()
    need(sha256(raw).hexdigest() == SHA[group], "pin group " + str(group))
    mod = f"X64CheckerBytes{block:04}"
    data = raw.decode().split(f"Module {mod}.", 1)[1].split(f"End {mod}.", 1)[0]
    need(f"Definition startAddress : Z := {start}." in data, "virtual address")
    index = start
    selected = {}
    for row in re.findall(r"map B \[([\d;]+)\]", data):
        octets = words(row)
        if lo <= index < hi:
            selected[index - lo] = octets
        index += len(octets)
    need(index == end and 0 in selected and
         sum(map(len, selected.values())) == hi - lo, "slice size " + name)
    program = b"".join(selected.values())
    literal, = re.findall(r"Definition " + name + r"Octets : list Z :=\s*\[([\s\d;]+)\]\.", code)
    need(words(literal) == program, "literal " + name)
    need(f"firstn {hi-lo} (skipn {lo-start} (blockBytes {mod}.linkedBlock))" in code,
         "linked slice position")
    need(f"Definition {name}Start b := W (b + {lo})." in code, "bias base " + name)
    definitions = re.findall(r"^Lemma " + name + r"_(\d+) b : ReservedRow \("
                             + name + r"Start b\) " + name + r"Octets (\d+) (\d+) (.+?)\n    (.+?)\.", code, re.M)
    need([(int(i), int(j), int(size)) for i,j,size,_,_ in definitions] ==
         [(i, i, len(row)) for i,row in selected.items()], name + " instruction boundaries")
    hits = []
    for i,j,size,dest,op in definitions:
        i = int(i)
        row = selected[i]
        if row[0] in (0x72, 0x75, 0xeb, 0xe8):
            signed = int.from_bytes(row[1:], "little", signed=True)
            actual = lo + i + len(row) + signed
            want = "(seqPC b)" if actual == 1587114 else f"(offset ({name}Start b) {actual-lo})"
            instr = {0x72: "JumpIf CB", 0x75: "JumpIf CNE", 0xeb: "Jump", 0xe8: "Call"}[row[0]]
            need(dest == want and op == f"({instr} EmptyString)", f"branch {name}_{i}")
            need(f"transfer_here ({name}Start b) {i} {len(row)} ({signed}) {want} {op}" in code, "jump argument")
            hits.append((lo+i,actual))
        else:
            need(dest == "(W 0)", "non-transfer destination")
        need(len(re.findall(r"\(" + name + "_" + str(i) + r" b\)", code)) == 1,
             "missing or repeated instruction use " + name + "_" + str(i))
    need(len(hits) == 3, name + " targets")
    print(name, len(selected), "instructions", len(program), "bytes", sha256(program).hexdigest(), hits)
    return program


def delimiters(s,mod):
    stripped = re.sub(r"\(\*.*?\*\)", "", s, flags=re.S)
    pending = []
    for pos, ch in enumerate(stripped):
        if ch in "([{":
            pending.append((ch,pos))
        elif ch in ")]}":
            need(pending and pending[-1][0] == dict(zip(")]}", "([{"))[ch], mod+" unbalanced near "+stripped[max(pos-40,0):pos+10])
            pending.pop()
    need(not pending, mod+" delimiters")


def main():
    seen = {"X64CheckerLink", "AguaCheckerTable", "AguaCheckerAbi", "AguaCheckerCompleteDriverExecution"}
    seen.update(f"X64Checker{part}{number:03}" for part in ("Group", "Segment") for number in range(7))
    texts = []
    names = []
    for mod in MODULES:
        s = source(mod)
        delimiters(s,mod)
        refs = re.findall(r"From ConLeche Require Import ([\w\s]+)\.", s)
        need(len(refs) == 1, mod + " imports")
        for dep in refs[0].split():
            need(dep in seen or (dep not in MODULES and (BASE / (dep + ".v")).is_file()),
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
         and all_names[181:284] == names, "report ordered query list")
    need(len(names) == len(set(names)) == 103, "public query count")
    imports = re.findall(r"From ConLeche Require Import ([\w\s]+)\.", group)[0].split()
    need(imports[14:24] == MODULES, "report import order")
    code = "\n".join(texts)
    reply = extract(65, 1761080, 1764280, 1763536, 1763678, "reply", code)
    route = extract(43, 1672617, 1676162, 1675117, 1675187, "route", code)
    image, = re.findall(r"Definition imageBytes : list Z := \[([\s\d;]+)\]\.", original("X64DeclineBytes"))
    need(route == words(image)[55:125], "driver prefix identity")
    need("Definition seqPC b := W (b + 1587114)." in code, "phase B address")
    need([int.from_bytes(reply[i+3:i+7], "little") for i in [100,111,122]] == [42888,42896,42904], "result slots")
    need([int.from_bytes(reply[i+3:i+7], "little") for i in [33,40,47,54]] == [43016,43024,43032,43008], "save slots")
    need("GPost G (stackHigh G) (machine a) (machine s) ->" in texts[-1], "frame hypothesis")
    need("Stopped b input pins s /\\ LoadedImage (checkerImage b) (dmem (machine s))" in texts[-2], "stopped image hypothesis")
    head = texts[-1].split("Theorem mapped_reply ", 1)[1].split("Proof.", 1)[0]
    need("LoadedImage" not in head and "Stopped b input pins s" in head and
         "exists m, Normal b G input pins m s" in head, "unneeded image assumption")
    old = original("X64DriverNumericCheckA").split("Theorem mapped_check_a ", 1)[1].split("  InitialSource", 1)[0]
    need("  ReaderInputs"+head.split("  ReaderInputs",1)[1].split("  ReadyAtEnter",1)[0] ==
         "  ReaderInputs"+old.split("  ReaderInputs",1)[1], "external premise mismatch")
    print("STATIC SOURCE ONLY",len(MODULES),"proof modules,",len(names),"ordered queries")
    for mod in MODULES + [REPORT]:
        print(sha256(source(mod).encode()).hexdigest(), mod + ".v")


if __name__ == "__main__":
    main()
