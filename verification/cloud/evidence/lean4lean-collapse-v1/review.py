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
BUILD = "fresh-6"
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


def review():
    manifest = (HERE / "archives.sha256").read_bytes()
    need(digest(manifest) == "8403dfe702a01c2e4c0b207bc012480bb9b88f00f5dd1dc1135580d1b85d7a6a", "manifest")
    for line in manifest.decode().splitlines():
        sha, entry = line.split("  ")
        need(digest((HERE / entry).read_bytes()) == sha, entry)
    build = NATIVE / "recovery/dependent" / BUILD
    arc = HERE / "commands.tar.gz"
    blocks = {}
    with tarfile.open(arc, "r:gz") as stream:
        for item in stream:
            if item.isdir():
                continue
            need(item.isfile(), item.name)
            job = Path(item.name).parent
            need(job.parent == Path(f"{BUILD}/evidence"), job)
            files = blocks.setdefault(job.name, {})
            name = Path(item.name).name
            need(name not in files, name)
            files[name] = stream.extractfile(item).read()
    src = CLOUD / "lean4lean/dependent/collapse"
    result = json.loads((HERE / "result.json").read_bytes())
    need(result["proof_acceptance"] is result["full_port_complete"] is False and
         result["recursive_kernel_checked"] is True, "scope")
    pins = json.loads((src / "pins.json").read_bytes())
    rows = pins["files"]
    queries = pins["assumptions"]
    closed = [mod + "." + q for mod, names in queries.items() for q in names]
    need(result["closed"] == closed and len(set(closed)) == len(closed) == 358, "queries")
    need(len(blocks) == len(rows) + 2 == 109, "job count")
    need(result["library_sha256"] == "cc65b4fbb5302fc0c7cea21d686f386dd22e81e817d5c364f0ce5b09e19d01ed",
         "recorded toolchain")
    need(len(result["summary"]) == 4 and set(result["summary"].values()) == {"empty"}, "recorded summary")
    for row in rows:
        p = Path(row["path"])
        if row["namespace"] != "LeanPort":
            data = (CLOUD.parents[1] / p).read_bytes()
            need(digest(data) == row["sha256"], p)
            if row["namespace"] == "Joint":
                need(query_names(data.decode()) == queries[p.stem], p)
    inputs = {str(ORIGINAL / name): digest((CLOUD / name).read_bytes())
              for name in ("lean4lean/dependent/collapse/pins.json", "lean4lean/dependent/collapse/check.py", "linux_job.py",
                           "rocq_dependencies.py", "rocq_fresh_v2.py")}
    for name, field in [("pins.json", "pins"), ("check.py", "driver")]:
        need(inputs[str(ORIGINAL / "lean4lean/dependent/collapse" / name)] == result[field + "_sha256"], name)
    paths = [row["namespace"] + "/" + Path(row["path"]).name for row in rows]
    targets = [p[:-2].replace("/", ".") for p in paths]
    need(targets == result["targets"] and len(set(targets)) == len(rows), "selection")
    for p, row in zip(paths, rows, strict=True):
        inputs[str(build / p)] = row["sha256"]
    flags = "-Q LeanPort LeanPort -Q Joint Joint".split()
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
        expected = {"request.json", "admission.json", "command.log", "samples.jsonl"}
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
            need(sorted(order) == sorted(paths), "order")
        elif i <= len(rows):
            module = order[i-1]
            tool, args, seconds, gib = "coqc", ["-q"] + flags + [module], 300, 4
            outs = [str(build / (module + "o"))]
            if module.startswith("Joint/"):
                need(log.splitlines() == ["Closed under the global context"] * len(queries[Path(module).stem]), "answers")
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
            from collections import Counter
            lines = Counter(log.splitlines())
            for q in closed:
                need(lines["  checking cst:Joint." + q] == 1, q)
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
        need(r["status"] == "command_passed_not_proof_accepted" and r["exit_code"] == 0
             and r["failure"] is None and list(r["outputs"]) == outs, "status")
        inputs.update(r["outputs"])
    need(receipts == result["receipts"], "receipt index")
    need(total == 1446, "sample count")
    print(f"{BUILD}, {len(blocks)} commands, {total} samples, {len(rows)} libraries, "
          f"{len(closed)} closed queries, 4 empty categories")


if __name__ == "__main__":
    review()
    print("proof_acceptance=false full_port_complete=false")
