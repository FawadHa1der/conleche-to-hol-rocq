"""Fresh, separate Rocq replay for the two pinned Rocq projects and the Joint theorems."""
import argparse
import hashlib
import json
import os
import re
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
CLOUD = HERE.parents[1]
ROOT = CLOUD.parents[1]
CONTROLS = {
    CLOUD / "linux_job.py": "d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6",
    CLOUD / "rocq_fresh_v2.py": "437f1a1d9c950bb555b89a3ac7daf54d8e9eab6cceafea5e34f63e5af53120fa",
    CLOUD / "rocq_dependencies.py": "e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c",
    HERE / "pins.json": "d36bec4496074f9fd9988cd819ab2d824c5025b05e80b5f1ed9346471125a1fd",
}
LIBS = "cc65b4fbb5302fc0c7cea21d686f386dd22e81e817d5c364f0ce5b09e19d01ed"


def require(ok, what):
    if not ok:
        raise RuntimeError(str(what))


def verify_controls():
    for path, digest in CONTROLS.items():
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, path)


verify_controls()
sys.path.insert(0, str(CLOUD))
import linux_job as job
import rocq_fresh_v2 as fresh


def query_names(source):
    """Qualify the simple queries in these files by their explicit Rocq modules."""
    stack = []
    names = []
    for line in source.splitlines():
        match = re.fullmatch(r"(Module|End|Print Assumptions) (\w+(?:\.\w+)*)\.", line)
        if match:
            command, name = match.groups()
            if command == "Module":
                stack.append(name)
            elif command == "End":
                if stack and stack[-1] == name:
                    stack.pop()
            else:
                names.append(".".join(stack + [name]))
    if stack or len(names) != source.count("Print Assumptions "):
        raise ValueError("unsupported query format")
    return names


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean_root", type=Path)
    parser.add_argument("build", type=Path)
    parser.add_argument("--prefix", type=Path, default=Path("/workspace/.proof-native/opam/conleche-linux"))
    args = parser.parse_args()
    prefix = args.prefix.resolve(strict=True)
    build = args.build.resolve()
    build.mkdir()
    for name in ["COQPATH", "ROCQPATH", "OCAMLPARAM", "OCAMLRUNPARAM"]:
        require(not os.environ.get(name), name)
    paths = {"ROCQLIB": "lib/coq", "COQLIB": "lib/coq", "ROCQRUNTIMELIB": "lib/rocq-runtime",
             "OCAMLLIB": "lib/ocaml", "OCAMLPATH": "lib", "CAML_LD_LIBRARY_PATH": "lib/stublibs"}
    os.environ.update({k: str(prefix / v) for k, v in paths.items()})
    os.environ["PATH"] = str(prefix / "bin") + os.pathsep + os.environ.get("PATH", "")
    pins = json.loads((HERE / "pins.json").read_bytes())
    sources = {}
    originals = {}
    for row in pins["files"]:
        ns = row["namespace"]
        src = (args.lean_root if ns == "LeanPort" else ROOT) / row["path"]
        sources[Path(ns) / src.name] = (src, row["sha256"])
    queries = pins["assumptions"]
    require(len(sources) == len(pins["files"]), "duplicate source")
    require({p.stem for p in sources if p.parent.name == "Joint"} == set(queries), "joint targets")
    flags = ["-Q", "ConLeche", "ConLeche", "-Q", "LeanPort", "LeanPort", "-Q", "Joint", "Joint"]
    driver = Path(__file__).resolve()
    originals[driver] = job.sha(driver)
    inputs = list(CONTROLS) + [driver]
    for rel, (src, digest) in sources.items():
        require(job.sha(src) == digest, src)
        originals[src] = digest
        dest = build / rel
        dest.parent.mkdir(exist_ok=True)
        shutil.copyfile(src, dest)
        require(job.sha(dest) == digest, dest)
        originals[dest] = digest
        inputs.append(dest)
    tools = fresh.libraries(prefix)

    def verify():
        verify_controls()
        for path, expected in originals.items():
            require(job.sha(path) == expected, path)
        require({p.relative_to(build) for p in build.glob("*/*.vo")} ==
                {p.relative_to(build) for p in inputs if p.suffix == ".vo"}, "object set")

    def libraries():
        raw = json.dumps(fresh.libraries(prefix), sort_keys=True).encode()
        require(hashlib.sha256(raw).hexdigest() == LIBS, "Linux toolchain changed")

    libraries()
    records = []

    def run(tool, opts, outs, timeout, cap):
        verify()
        cmd = [str(prefix / "bin" / tool)] + opts
        saved_inputs = list(inputs)
        attempt, receipt = job.run(cmd, build, build / "evidence", saved_inputs, outs,
                                   timeout, cap * job.GIB, 7 * job.GIB)
        print(tool, opts[-1], receipt["status"], attempt.name, flush=True)
        log = (attempt / "command.log").read_text()
        if receipt["status"] != "command_passed_not_proof_accepted":
            print(log[-1200:], flush=True)
            raise RuntimeError(receipt["failure"])
        fresh.verify_policy(receipt, fresh.runner_policy(timeout, cap * job.GIB))
        path = attempt / "receipt.json"
        saved = {"receipt": str(path), "receipt_sha256": job.sha(path)}
        fresh.checked_receipt(saved, cmd, build, saved_inputs, outs, tools["bin/" + tool])
        records.append((saved, cmd, saved_inputs, outs, tools["bin/" + tool]))
        for out in outs:
            originals[out] = job.sha(out)
            inputs.append(out)
        return log

    order = [str(p) for p in sources]
    dep = run("coqdep", flags + ["-sort"] + order, [], 120, 1).split()
    require(len(dep) == len(order) and set(dep) == set(order), dep)
    for name in dep:
        log = run("coqc", ["-q"] + flags + [name], [(build / name).with_suffix(".vo")], 300, 4)
        if name.startswith("Joint/"):
            names = queries[Path(name).stem]
            printed = query_names((build / name).read_text())
            require(printed == names and len(set(names)) == len(names) > 0, name)
            require(log.splitlines() == ["Closed under the global context"] * len(names), (name, log))
    verify()
    libraries()
    targets = [str(p.with_suffix("")).replace("/", ".") for p in sources]
    log = run("coqchk", ["-o"] + flags + targets, [], 3600, 4)
    summary = fresh.kernel_summary(log)
    require(log.count("Modules were successfully checked") == 1, "kernel completion")
    reached = re.findall(r"^Checking library: ((?:Joint|LeanPort|ConLeche)\..+)$", log, re.M)
    require(sorted(reached) == sorted(targets), "kernel target set")
    checked = re.findall(r"^  checking cst:Joint\.(\w+(?:\.\w+)+)$", log, re.M)
    closed = [mod + "." + q for mod, names in queries.items() for q in names]
    for q in closed:
        require(checked.count(q) == 1, q)
    for saved, cmd, reads, outs, exe in records:
        fresh.checked_receipt(saved, cmd, build, reads, outs, exe)
    verify()
    libraries()
    job.exclusive_json(build / "result.json", dict(
        targets=targets, driver_sha256=originals[driver], closed=closed,
        library_sha256=LIBS, pins_sha256=CONTROLS[HERE / "pins.json"], receipts=[row[0] for row in records],
        summary=summary, recursive_kernel_checked=True, proof_acceptance=False, full_port_complete=False,
        scope="Dependent observers and injectivity research only"))
    print("Joint recursive check passed", summary)


if __name__ == "__main__":
    main()
