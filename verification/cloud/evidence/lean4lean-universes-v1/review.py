"""Verify archived command chains without importing proof objects or running a prover."""
from hashlib import sha256
import json
from pathlib import Path
import re
import tarfile

HERE = Path(__file__).resolve().parent
CLOUD = HERE.parents[1]
ORIGINAL = Path("/workspace/conleche-to-hol-rocq/verification/cloud")
NATIVE = Path("/workspace/.proof-native")
DIGESTS = [
    "c5c0b96720d3d39d4c3dc3f3dc77fde059b8c0c3d3206abcf2a42d743adc8a15",
    "1c15ff59c348e7bbb6a2f94c49bcc1933fbbf31764100719ecfde2e33497f7d4",
]
SOURCES = [
    "d0aebc2fa93b559f799ace3f3240f6081c93b77236801c6fd79494b8812356cb",
    "18a410afd7d30ef3233aa012483373be383114ea0abbadc2227aff2975f2f5b5",
]
QUERIES = ("semantics_iff comparison_sound sort_rule prop_exact cnf_semantics "
           "sat_excludes_both single_clause_excludes_both different_verdicts").split()
TOOLS = {
    "coqc": "c8012b0974b79d98519d585ea304be9b921a8491773fb234d2586d0bde24caf8",
    "coqdep": "6ec29426b3ded9d6f1fbca787952a5136f36b319c5b59471318fadacc1442aea",
    "coqchk": "ace9f82abc339b430043da33a51463f988fb962eaed714f0b16f8dc28964b576",
}


def need(value, detail):
    if not value:
        raise ValueError(detail)


def digest(data):
    return sha256(data).hexdigest()


def review(k):
    build = NATIVE / "recovery/lean-bridge" / f"run-{k}"
    arc = HERE / f"commands-{k}.tar.gz"
    need(digest(arc.read_bytes()) == DIGESTS[k-1], arc)
    blocks = {}
    with tarfile.open(arc, "r:gz") as stream:
        for item in stream:
            if item.isdir():
                continue
            need(item.isfile(), item.name)
            job = Path(item.name).parent
            need(job.parent == Path(f"run-{k}/evidence"), job)
            files = blocks.setdefault(job.name, {})
            name = Path(item.name).name
            need(name not in files, name)
            files[name] = stream.extractfile(item).read()
    need(len(blocks) == 14 + k, "job count")
    src = CLOUD / "lean4lean"
    proof = (HERE / "attempt-1.v.txt" if k == 1 else src / "UniverseBridge.v").read_bytes()
    result = (HERE / "result.json").read_bytes()
    need(digest(result) == "1567033ffa1953d4917874cb0f13e9377b28dfce4ed34fefde7ad31a496d0d2d", "result")
    result = json.loads(result)
    need(result["proof_acceptance"] is result["full_port_complete"] is False and
         result["recursive_kernel_checked"] is True, "scope")
    need(digest(proof) == SOURCES[k-1], "bridge source")
    if k == 2:
        need(re.findall(rb"^Print Assumptions (\w+)\.$", proof, re.M) == [q.encode() for q in QUERIES],
             "assumption queries")
    inputs = {str(ORIGINAL / name): digest((CLOUD / name).read_bytes())
              for name in ("lean4lean/pins.json", "lean4lean/check.py", "linux_job.py",
                           "rocq_dependencies.py", "rocq_fresh_v2.py")}
    for name, field in [("pins.json", "pins"), ("check.py", "driver")]:
        need(inputs[str(ORIGINAL / "lean4lean" / name)] == result[field + "_sha256"], name)
    rows = json.loads((src / "pins.json").read_bytes())["files"]
    paths = [row["namespace"] + "/" + Path(row["path"]).name for row in rows] + ["Joint/UniverseBridge.v"]
    targets = [p[:-2].replace("/", ".") for p in paths]
    need(targets == result["targets"] and len(set(targets)) == 14, "selection")
    for p, sha in zip(paths, [r["sha256"] for r in rows] + [SOURCES[k-1]], strict=True):
        inputs[str(build / p)] = sha
    flags = "-Q ConLeche ConLeche -Q LeanPort LeanPort -Q Joint Joint".split()
    receipts = []
    order = []
    total = 0
    timeline = sorted(blocks.items(), key=lambda item: json.loads(item[1]["receipt.json"])["started_utc"])
    end = ""
    for i, (job, files) in enumerate(timeline):
        saved = files["receipt.json"]
        receipts.append(dict(receipt=str(build / "evidence" / job / "receipt.json"),
                             receipt_sha256=digest(saved)))
        r = json.loads(saved)
        need(end < r["started_utc"] <= r["finished_utc"], "serial command times")
        end = r["finished_utc"]
        request = json.loads(files["request.json"])
        failed = k == 1 and i == 14
        expected = {"request.json", "admission.json", "command.log", "samples.jsonl"}
        if not failed:
            expected.add("final-memory.json")
        need(set(files) == expected | {"receipt.json"} and
             r["evidence_files"] == {n: digest(files[n]) for n in expected}, job)
        need(request["status"] == "not_started" and request["failure"] is request["exit_code"] is None
             and all(request[x] == r[x] for x in request.keys() - {"status", "failure", "exit_code"}), job)
        need(r["inputs"] == inputs and r["cwd"] == str(build) and
             r["runner_sha256"] == inputs[str(ORIGINAL / "linux_job.py")], "input chain")
        need(r["proof_acceptance"] is r["full_port_complete"] is False, "proof flag")
        log = files["command.log"].decode()
        outs = []
        if i == 0:
            tool, args, seconds, gib = "coqdep", flags + ["-sort"] + paths, 120, 1
            order = log.split()
            need(sorted(order) == sorted(paths) and order[-1] == paths[-1], "order")
        elif i <= 14:
            module = order[i-1]
            tool, args, seconds, gib = "coqc", ["-q"] + flags + [module], 300, 4
            outs = [str(build / (module + "o"))]
            if i == 14 and not failed:
                need(log.splitlines() == ["Closed under the global context"] * len(QUERIES), "answers")
        else:
            tool, args, seconds, gib = "coqchk", ["-o"] + flags + targets, 3600, 4
            started = re.findall(r"^Checking library: ((?:ConLeche|LeanPort|Joint)\..+)$", log, re.M)
            need(sorted(started) == sorted(targets), "kernel selection")
            need(log.count("Modules were successfully checked") == log.count("CONTEXT SUMMARY") == 1, "summary")
            lines = [s.strip() for s in log.split("CONTEXT SUMMARY")[1].splitlines() if s.startswith("*")]
            need(lines == ["* Theory: Set is predicative", "* Theory: Rewrite rules are not allowed"] +
                 ["* " + c + " <none>" for c in ("Axioms:", "Constants/Inductives relying on type-in-type:",
                  "Constants/Inductives relying on unsafe (co)fixpoints:", "Inductives whose positivity is assumed:")],
                 lines)
            for q in QUERIES:
                need(log.splitlines().count("  checking cst:Joint.UniverseBridge." + q) == 1, q)
        exe = str(NATIVE / "opam/conleche-linux/bin" / tool)
        need(r["command"] == [exe] + args and r["executable"] == dict(path=exe, sha256=TOOLS[tool]), tool)
        need(r["expected_outputs"] == outs, "expected outputs")
        pol = r["policy"]
        need(pol["timeout_seconds"] == seconds and pol["reserve_bytes"] == 7 << 30 and
             pol["rss_cap_bytes"] == gib << 30 and pol["sampling_seconds"] == 0.1, "limits")
        samples = [json.loads(line) for line in files["samples.jsonl"].splitlines()]
        need(samples and all(s["elapsed_seconds"] < seconds and
             sum(m["rss_bytes"] for m in s["members"]) <= gib << 30 and
             s["memory"]["effective_headroom_bytes"] >= 7 << 30 for s in samples), "samples")
        total += len(samples)
        if failed:
            need(r["status"] == "command_failed" and r["exit_code"] == 1 and
                 "rho (key 0)" in log and "line 79" in log and "Error:" in log, "first error")
        else:
            need(r["status"] == "command_passed_not_proof_accepted" and r["exit_code"] == 0
                 and r["failure"] is None and list(r["outputs"]) == outs, "status")
            inputs.update(r["outputs"])
    if k == 2:
        need(receipts == result["receipts"], "receipt index")
    print(f"run {k}, {len(blocks)} commands, {total} samples, " +
          ("bridge compilation failed as recorded" if k == 1 else "14 libraries, 8 closed queries, 4 empty categories"))


if __name__ == "__main__":
    review(1)
    review(2)
    print("proof_acceptance=false full_port_complete=false")
