"""Validate content-addressed Linux command evidence before HOL composition."""
import hashlib
import json
from pathlib import Path
import re

from linux_job import sha


def decode_hex(text):
    if not re.fullmatch(r"(?:[0-9a-f]{2})+", text):
        raise ValueError("invalid nonempty even hexadecimal encoding")
    return bytes.fromhex(text).decode("utf-8")


def registry_rows(lines, marker, type_registry):
    rows = [line.split("\t")[1:] for line in lines if line.startswith(marker + "\t")]
    if not rows:
        raise ValueError("empty registry: " + marker)
    names = []
    for index, row in enumerate(rows):
        if len(row) != 3 or row[0] != str(index):
            raise ValueError("invalid registry row shape/index")
        names.append(decode_hex(row[1]))
        if type_registry:
            if not re.fullmatch(r"0|[1-9][0-9]*", row[2]):
                raise ValueError("invalid type arity")
        else:
            decode_hex(row[2])
    if len(set(names)) != len(names):
        raise ValueError("duplicate registry names")
    return rows


def mapping_sha(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def verify_input_chain(receipts, final_inputs):
    generated = {path for receipt in receipts for path in receipt["outputs"]}
    expected = {path: digest for path,digest in final_inputs.items() if path not in generated}
    for receipt in receipts:
        if receipt["inputs"] != expected:
            raise ValueError("command input provenance chain is incomplete or out of order")
        expected.update(receipt["outputs"])
    if expected != final_inputs:
        raise ValueError("final input/output provenance map mismatch")


def command_record(label, attempt, record):
    return {"label": label, "attempt": str(attempt), "status": record["status"],
            "receipt_sha256": sha(Path(attempt) / "receipt.json"),
            "command": record["command"], "cwd": record["cwd"],
            "executable": record.get("executable"), "runner_sha256": record["runner_sha256"],
            "inputs_sha256": mapping_sha(record.get("inputs", {})),
            "outputs": record.get("outputs", {})}


def verify_command(entry, runner_hash, checked_files=None):
    """Require the recorded request, actual result, artifacts and logs to agree.

    checked_files caches verified file digests within one serial verification;
    this is evidence integrity, not a claim that unsigned receipts resist an
    adversary who can rewrite the entire workspace and its trusted review.
    """
    checked_files = {} if checked_files is None else checked_files
    attempt = Path(entry["attempt"])
    receipt_path = attempt / "receipt.json"
    if sha(receipt_path) != entry["receipt_sha256"]:
        raise ValueError("command receipt hash mismatch")
    receipt = json.loads(receipt_path.read_text())
    if not receipt["command"] or len(set(receipt["expected_outputs"])) != len(receipt["expected_outputs"]) or set(receipt["inputs"]) & set(receipt["expected_outputs"]):
        raise ValueError("invalid command/input/output shape")
    if receipt["status"] != "command_passed_not_proof_accepted" or receipt["exit_code"] != 0 or receipt["failure"] is not None:
        raise ValueError("command did not pass")
    for key in ("status", "command", "cwd", "executable", "runner_sha256", "outputs"):
        if receipt[key] != entry[key]:
            raise ValueError("command manifest/receipt mismatch: " + key)
    if receipt["runner_sha256"] != runner_hash:
        raise ValueError("unexpected runner hash")
    if mapping_sha(receipt["inputs"]) != entry["inputs_sha256"]:
        raise ValueError("command input map mismatch")
    evidence = receipt["evidence_files"]
    if not {"request.json", "admission.json", "command.log", "samples.jsonl", "final-memory.json"} <= evidence.keys():
        raise ValueError("incomplete command evidence")
    for name, digest in evidence.items():
        if Path(name).name != name or sha(attempt / name) != digest:
            raise ValueError("evidence hash mismatch: " + name)
    request = json.loads((attempt / "request.json").read_text())
    for key in ("command", "cwd", "executable", "inputs", "expected_outputs", "runner_sha256", "policy"):
        if request[key] != receipt[key]:
            raise ValueError("request/receipt mismatch: " + key)
    if set(receipt["expected_outputs"]) != set(receipt["outputs"]):
        raise ValueError("missing/unexpected command output")
    exe = receipt["executable"]
    if str(Path(receipt["command"][0]).resolve(strict=True)) != exe["path"]:
        raise ValueError("command executable identity mismatch")
    files = {**receipt["inputs"], **receipt["outputs"], exe["path"]: exe["sha256"]}
    for path, digest in files.items():
        if path not in checked_files:
            checked_files[path] = sha(path)
        if checked_files[path] != digest:
            raise ValueError("command artifact hash mismatch: " + path)
    return receipt
