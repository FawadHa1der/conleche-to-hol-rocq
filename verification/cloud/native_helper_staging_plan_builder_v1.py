"""Pure SOURCE-staging plan assembly; no writes, audits, tools or launches.

Missing bindings reject concrete rendering. A complete in-memory plan still
confers no resource/execution approval or actual provenance acceptance.
Load the frozen protocol from retained hash-checked bytes before this module.
"""
import copy
import hashlib
import json
import re
from pathlib import PurePosixPath
from native_followon_protocol_v1 import check_prerequisite_summaries, strict_json

ROOT = "/workspace/conleche-to-hol-rocq"
CLOUD = ROOT + "/verification/cloud"
PROOF = "/workspace/.proof-native"
RUNS = PROOF + "/native-followon-builds/v1"
JOBS = PROOF + "/native-helper-staging-jobs-v1"
PLANS = PROOF + "/native-helper-staging-plans-v1"
LOCK = "/workspace/.proof-linux/proof.lock"
PROTOCOL_SHA = "f6ae07ce209123cdcf7daf26965cd8810f33b6d4694a730616f7d65e9b20f73c"
PYTHON = {"path":"/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12", "sha256":"fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7"}
CONLECHE_AUDIT = {"path":CLOUD+"/evidence/native-conleche-actual-review-v2/actual-audit.json", "sha256":"dc47974c33cfb44251816e1a193ebdce24bf6e436cad4f1021fd2e40c06a5af0"}
CONLECHE_TERMINAL = {"path":PROOF+"/native-core-jobs-v1/conleche/20261204T010447-f0c8422cce7c476084fa7b8bcd8f3f3b/receipt.json", "sha256":"acb9a711172ebf73e7e9ee60bd1901c4a4acc06af95c4441451fd144e4ca4e33"}
AUDITOR_V2 = {"path":CLOUD+"/review_native_helper_stage_v2.py", "sha256":"f2c1c481fdce107296c853153fd6ee15f5309bca854652bb10499fb73e9fa432"}
CONTROL_PATHS = {"python":PYTHON["path"], "git":"/usr/bin/git", "git_core":"/usr/lib/git-core/git", "shell":"/usr/bin/dash"}
ORIGINS = {"conleche":PROOF+"/native-builds/v1/con-leche", "conagua":PROOF+"/native-builds/v1/con-agua", "Kraken":PROOF+"/native-builds/v1/con-agua/.lake/packages/Kraken"}
POLICY = {"timeout_seconds":1800,"rss_cap_bytes":2*1024**3,"reserve_bytes":7*1024**3,"sampling_seconds":0.1,"admission":"headroom >= RSS cap + reserve","live":"headroom >= reserve; summed process-group RSS <= cap","warning":"sampling is not an allocation reservation or hard cgroup limit"}
METADATA_INPUTS = {'/workspace/conleche-to-hol-rocq/verification/cloud/build_native_lean_core.py': 'f858d008d70dd93310332ecf31040f1ac9b18c3e8d22e1cbef8e898c65c4af88',
 '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/native-staging-v1/con-agua-source-inventory.json': 'fdcb61b9a5433c409e8b70871ca791206855c9e514c558bd93ec33aae3e38e1b',
 '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/native-staging-v1/con-leche-source-inventory.json': 'f088528b30af5e866ad998f6f78a4257b84cae267aa738c2b17aa9bf3a647c36',
 '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/native-staging-v1/kraken-source-inventory.json': '0d235d72f627ee4a6913f2b8f7c7cc501fe44e09b3c25a95ed8ed4ca95db96cb',
 '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/native-toolchain-v1/install-20261203T230454Z-ud4m4adg/conagua-inventory.json.gz': '085277597d0c720120b81d3876047a82be1f07212e8927134c526f6071f702f4',
 '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/native-toolchain-v1/install-20261203T230454Z-ud4m4adg/conleche-inventory.json.gz': '9a280560dfcf2f3e34e32b828f9a421430db64f1cd0ff8541b351a5d612b43ea',
 '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/native-toolchain-v1/install-20261203T230454Z-ud4m4adg/receipt.json': 'c91f3b5a0dc29c4ad13dd0a5e86bcd9ff006d0faacffdd4a0a48e70dee6db009',
 '/workspace/conleche-to-hol-rocq/verification/cloud/linux_job.py': 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6',
 '/workspace/conleche-to-hol-rocq/verification/cloud/native-helper-isolation-source-plan-v1.json': '3f9ea57c7c633be71b8c8f2ded9f8bb9284617a7f895ea5b28e71e8b4ebacab9',
 '/workspace/conleche-to-hol-rocq/verification/cloud/native_followon_coordinator_v1.py': 'c9a934aa5e12e2421e0f051fe0c5bd33e3a695b0811102a1ea0c50fb6d33be0c',
 '/workspace/conleche-to-hol-rocq/verification/cloud/native_followon_protocol_v1.py': 'f6ae07ce209123cdcf7daf26965cd8810f33b6d4694a730616f7d65e9b20f73c',
 '/workspace/conleche-to-hol-rocq/verification/cloud/native_followon_runtime_v1.py': 'c9d354c6e4269149c2cb17c3c563088230ca01dc7881e6caf8deb3a25d1852f1',
 '/workspace/conleche-to-hol-rocq/verification/cloud/native_helper_stage_contract_v1.py': '84559942a3000d2c50d71c43147222d889b50e62601bfd291e2a104b894d7575',
 '/workspace/conleche-to-hol-rocq/verification/cloud/prepare_native_helper_stage_v1.py': '1af08e7ca9cb4aeefad334a3a22a33f39164f732d6b2c1d6a7f4ad98e4e5aa08',
 '/workspace/conleche-to-hol-rocq/verification/cloud/review_native_conagua.py': 'd6822f2384f38d50c82b0cfd4e1c4ac2da865e3a7f455fbb20d65b0cd226798c',
 '/workspace/conleche-to-hol-rocq/verification/cloud/review_native_conleche_v2.py': 'df7e701cee75170e43471118bd8307778a8b910861f3453c219cb3e6225e62dc',
 '/workspace/conleche-to-hol-rocq/verification/cloud/review_native_helper_stage_v1.py': 'a9595dd05fd76c43429ec9d9e8bafb5293abf4bcfa17b708e97a319b3be9bd22',
 '/workspace/conleche-to-hol-rocq/verification/cloud/stage_native_helpers_v1.py': 'f5c3ae6baec932ac9267f65f4cb92524c718feddab701cb9cacb1a1b1d04228e'}
TARGETS = {'conagua': ['ConAgua.Checker.Prog',
             'ConAgua.Checker.ProgTab',
             'ConAgua.Checker.ProgI',
             'ConAgua.Compiler.Run',
             'ConAgua.Compiler.Abi',
             'ConAgua.AsmFile.CrossCheck',
             'ConAgua.E2E.Check',
             'ConRon.Dump.Pins',
             'romgen',
             'e2e-l',
             'e2e-ref',
             'e2e-diff'],
 'conleche': ['ConLecheTests']}


def require(value, message):
    if not value:
        raise ValueError(message)


def absolute(value):
    require(type(value) is str and value.startswith("/") and "\\" not in value,
            "canonical absolute path required")
    require(all(p not in {"", ".", ".."} for p in value[1:].split("/")) and
            all(ord(c) >= 32 and ord(c) != 127 for c in value), "unsafe absolute path")
    return value


def descriptor(value):
    require(type(value) is dict and set(value) == {"path", "sha256"}, "complete exact descriptor required")
    absolute(value["path"])
    require(type(value["sha256"]) is str and re.fullmatch(r"[0-9a-f]{64}", value["sha256"]),
            "actual externally supplied SHA256 binding required")
    return copy.deepcopy(value)


def locations(run_id):
    require(type(run_id) is str and re.fullmatch(r"[a-z0-9][a-z0-9_-]{0,95}", run_id), "invalid run ID")
    return {"run": RUNS + "/" + run_id, "evidence": JOBS + "/" + run_id,
            "plan": PLANS + "/" + run_id + ".json"}


def candidate(run_id="helper-source-stage-v1"):
    """A concrete incomplete proposal that is deliberately not a runtime plan."""
    paths = locations(run_id)
    return {
        "schema": "native_helper_source_stage_launch_candidate_v1",
        "run_id": run_id, "destinations": paths,
        "destination_absence_observed": None,
        "policy_proposal": copy.deepcopy(POLICY), "resource_caps_approved": False,
        "planned_controls": {name: copy.deepcopy(PYTHON) if name == "python" else
                             {"path": path, "sha256": None} for name, path in CONTROL_PATHS.items()},
        "origin_git_configs": {name: {"path": path + "/.git/config", "sha256": None}
                               for name, path in ORIGINS.items()},
        "default_audits": {"conleche": copy.deepcopy(CONLECHE_AUDIT), "conagua": None},
        "default_terminals": {"conleche": copy.deepcopy(CONLECHE_TERMINAL), "conagua": None},
        "metadata_inputs": copy.deepcopy(METADATA_INPUTS),
        "separately_bound_completed_stage_auditor": copy.deepcopy(AUDITOR_V2),
        "historical_v1_auditor_is_input_only_and_must_not_execute": True,
        "targets": copy.deepcopy(TARGETS), "initial_project_artifact_reuse_count": 0,
        "missing_bindings": ["conagua completed terminal and actual default audit",
                             "git/git_core/shell executable hashes and runtime alias checks",
                             "three local origin Git configuration hashes",
                             "fresh destination observation, both live default replays and source/tool checks",
                             "root review of exact concrete resource plan and command"],
        "stage_plan": None, "stage_plan_sha256": None, "runner_argv": None,
        "preflight_argv": None, "completed_stage_audit_argv": None,
        "execution_authorization": False, "launchable": False,
        "actual_prerequisites_replayed": False, "helper_builds_started": False,
        "proof_acceptance": False, "full_port_complete": False,
    }


def assemble(run_id, controls, origin_git_configs, audits):
    """Pure construction from complete explicit bindings, not authentication.

    `audits` contains exactly {descriptor, raw} per default phase. The frozen
    pure protocol rejects absent/invalid summaries; the existing runtime must
    still independently replay BOTH real audit chains before any staging write.
    No descriptor hash, supplied report or returned argv authorizes execution.
    """
    paths = locations(run_id)
    require(type(controls) is dict and set(controls) == set(CONTROL_PATHS), "all system controls required")
    bound_controls = {name: descriptor(item) for name, item in controls.items()}
    require(all(bound_controls[name]["path"] == path for name, path in CONTROL_PATHS.items()),
            "wrong system executable paths")
    require(bound_controls["python"] == PYTHON, "selected recorded Python identity differs")
    require(type(origin_git_configs) is dict and set(origin_git_configs) == set(ORIGINS),
            "all origin config anchors required")
    configs = {name: descriptor(item) for name, item in origin_git_configs.items()}
    require(all(configs[name]["path"] == path + "/.git/config" for name, path in ORIGINS.items()),
            "wrong local Git config paths")
    require(type(audits) is dict and set(audits) == {"conleche", "conagua"}, "both actual audit bindings required")
    summaries, audit_descriptors = {}, {}
    for phase in ("conleche", "conagua"):
        item = audits[phase]
        require(type(item) is dict and set(item) == {"descriptor", "raw"} and type(item["raw"]) is bytes,
                "exact retained audit descriptor/byte buffer required")
        audit_descriptors[phase] = descriptor(item["descriptor"])
        summaries[phase] = {"raw": bytes(item["raw"]), "sha256": audit_descriptors[phase]["sha256"]}
    require(audit_descriptors["conleche"] == CONLECHE_AUDIT, "pinned standalone conleche audit differs")
    check_prerequisite_summaries(summaries)
    terminals = {}
    for phase in ("conleche", "conagua"):
        audit = strict_json(summaries[phase]["raw"])
        terminals[phase] = descriptor({"path": audit["receipt"], "sha256": audit["receipt_sha256"]})
        receipt = PurePosixPath(terminals[phase]["path"])
        evidence = PurePosixPath(PROOF + "/native-core-jobs-v1/" + phase)
        require(receipt.name == "receipt.json" and receipt.parent.parent == evidence,
                "canonical completed default receipt required")
    require(terminals["conleche"] == CONLECHE_TERMINAL, "recorded standalone terminal differs")
    inputs = copy.deepcopy(METADATA_INPUTS)
    for item in [*bound_controls.values(), *configs.values(), *audit_descriptors.values()]:
        require(item["path"] not in inputs or inputs[item["path"]] == item["sha256"], "contradictory input anchors")
        inputs[item["path"]] = item["sha256"]
    for path in inputs:
        absolute(path)
        require(path != paths["plan"] and not any(PurePosixPath(path).is_relative_to(PurePosixPath(paths[k]))
                                                 for k in ("run", "evidence")), "input/output overlap")
    plan = {"schema": "native_helper_source_stage_plan_v1", "run_id": run_id,
            "run": paths["run"], "evidence": paths["evidence"], "cwd": ROOT,
            "policy": copy.deepcopy(POLICY), "targets": copy.deepcopy(TARGETS),
            "controls": bound_controls, "origin_git_configs": configs,
            "default_audits": audit_descriptors, "inputs": inputs,
            "initial_project_artifact_reuse_count": 0, "helper_builds_started": False,
            "proof_acceptance": False, "full_port_complete": False}
    raw = (json.dumps(plan, sort_keys=True, indent=2) + "\n").encode()
    digest = hashlib.sha256(raw).hexdigest()
    worker = [PYTHON["path"], "-I", "-B", CLOUD + "/stage_native_helpers_v1.py",
              "--plan", paths["plan"], "--plan-sha256", digest]
    runner = [PYTHON["path"], "-I", "-B", CLOUD + "/linux_job.py", "--cwd", ROOT,
              "--evidence", paths["evidence"], "--timeout", "1800", "--rss-gib", "2",
              "--reserve-gib", "7", "--lock", LOCK]
    for name in sorted({**inputs, paths["plan"]: digest}):
        runner += ["--input", name]
    outputs = [paths["run"] + "/control/" + name for name in ("stage.json", "sources.json")]
    for name in outputs:
        runner += ["--output", name]
    return {"plan": plan, "plan_bytes": raw, "plan_path": paths["plan"], "plan_sha256": digest,
            "runner_argv": runner + ["--"] + worker,
            "preflight_argv": [PYTHON["path"], "-I", "-B", CLOUD + "/prepare_native_helper_stage_v1.py",
                               "--plan", paths["plan"], "--plan-sha256", digest],
            "completed_stage_auditor": copy.deepcopy(AUDITOR_V2), "default_terminals": terminals,
            "completed_stage_receipt": None, "completed_stage_audit_argv": None,
            "actual_prerequisites_replayed": False, "destination_absence_observed": None,
            "resource_caps_approved": False, "execution_authorization": False,
            "launchable": False,
            "helper_builds_started": False, "proof_acceptance": False, "full_port_complete": False}
