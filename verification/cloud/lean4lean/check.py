"""Fresh, separate Rocq replay for the two pinned universe implementations."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
CLOUD = HERE.parent
ROOT = CLOUD.parents[1]
CONTROLS = {
    CLOUD / "linux_job.py": "d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6",
    CLOUD / "rocq_fresh_v2.py": "437f1a1d9c950bb555b89a3ac7daf54d8e9eab6cceafea5e34f63e5af53120fa",
    CLOUD / "rocq_dependencies.py": "e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c",
    HERE / "pins.json": "9679b71598a008b621f237cfdbc80dcb89485fe77188f1b5ed1ddc24a4310c0e",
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
        src = (ROOT if ns == "ConLeche" else args.lean_root) / row["path"]
        sources[Path(ns) / src.name] = (src, row["sha256"])
    bridge = HERE / "UniverseBridge.v"
    sources[Path("Joint") / bridge.name] = (bridge, job.sha(bridge))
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
        if name == "Joint/UniverseBridge.v":
            require(log.count("Closed under the global context") == 8, log)
    verify()
    libraries()
    targets = [str(p.with_suffix("")).replace("/", ".") for p in sources]
    log = run("coqchk", ["-o"] + flags + targets, [], 3600, 4)
    summary = fresh.kernel_summary(log)
    for target in targets:
        require(log.splitlines().count("Checking library: " + target) == 1, target)
    for saved, cmd, reads, outs, exe in records:
        fresh.checked_receipt(saved, cmd, build, reads, outs, exe)
    verify()
    libraries()
    job.exclusive_json(build / "result.json", dict(
        targets=targets, driver_sha256=originals[driver], bridge_sha256=originals[bridge],
        library_sha256=LIBS, pins_sha256=CONTROLS[HERE / "pins.json"], receipts=[row[0] for row in records],
        summary=summary, recursive_kernel_checked=True, proof_acceptance=False, full_port_complete=False,
        scope="Separate universe comparison experiment only"))
    print("Joint recursive check passed", summary)


if __name__ == "__main__":
    main()
