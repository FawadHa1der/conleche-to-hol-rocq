"""Prepare inert F8/F9 serial recipe from frozen repository metadata only."""
from pathlib import Path, PurePosixPath
from types import SimpleNamespace
import ast
import hashlib
import json
import re

ROOT = Path(__file__).absolute().parents[4]
BASE = "verification/cloud/evidence/name-promotion-f8-f9-serial-source-v1"
DOC = "verification/cloud/NAME_PROMOTION_F8_F9_SERIAL_SOURCE_RECIPE_V1.md"
PLAN = "verification/cloud/name-promotion-f8-f9-linux-dependencies-v1.json"
PINS = "verification/cloud/name-promotion-f8-f9-linux-source-pins-v1.json"
RECIPE = "verification/cloud/name-promotion-f8-f9-serial-source-recipe-v1.json"
REPORT = "verification/cloud/name-promotion-f8-f9-serial-source-preparation-v1.json"
ROOT_REVIEW = "verification/cloud/name-promotion-f9-scratch-reset-typed-sequence-root-source-review-v1.json"
DEPENDENCIES = "verification/cloud/evidence/name-promotion-f9-scratch-reset-typed-sequence-source-v1/dependencies.json"
OLD_PLAN = "verification/cloud/persistent-string-promotion-linux-dependencies-v4.json"
REUSE = "verification/cloud/evidence/persistent-string-promotion-launch-source-v4/original583-reuse-derivation.json"
V8 = "verification/cloud/persistent-string-promotion-launcher-candidate-v8.json"
FLAGS = {"source_only": True, "execution_authorization": False, "compiler_launch_authorized": False,
         "proof_acceptance": False, "full_port_complete": False}
FROZEN = {
    ROOT_REVIEW: "c4a7d08e1890cf7e4b34e8be0be89f50707d10b8b057977f78fb7fc7ade60abe",
    DEPENDENCIES: "99047a062ff4bea4740e67f7267a351cdefbfd7467d0f4993b19f5793faa7f83",
    OLD_PLAN: "1bac165f379a12d67878c060f8731a9023489d5ec461cce73150391254044e60",
    REUSE: "b283e998a0acd60f024549dd5b724524cfe94cf6fb4b2b86d1fbcd8f49d5900b",
    V8: "9bb68ebb603d93eaadebe1cb4c3ae7f4e996cbb89add10adff0863ee64e0645e",
    "verification/cloud/linux-full-toolchain-inventory-v1.json": "d84dda8a18059465e9424b3c8cd5acc0cb32756962ca1260806c7faab7302c25",
    "verification/cloud/evidence/partial583-independent-v1/actual-review-v1.json": "83513e12f0a1c6be369c5250eb8d4f07266a078b26bca1af81a158d1b24ed332",
    "verification/cloud/rocq_extend_partial_v3.py": "0e7ad07f9dd7793d0dafed45026bcf71df2aff287386f9954a8e5a60d3590417",
    "verification/cloud/review_rocq_extension_v3.py": "35c6196546c0394ee37eb7136a9f73b9d28b31b411d77eb90c2d5aa242778281",
    "verification/cloud/rocq_extend.py": "d68c6f2a844f83e35fccb12ae2877a0035f6c9ec4de7c3344fe8f9a3676b5aaa",
    "verification/cloud/rocq_partial.py": "5172bd4bfc24d8d70fcff0f4a0382ac4424b2a06a602edb71ac5de16b36ab271",
    "verification/cloud/rocq_fresh.py": "b640fdbc3a6027ef85de1561dd918f8cf225321e6c39f4fd38bc48d046ce826f",
    "verification/cloud/linux_job.py": "d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6",
    "verification/cloud/rocq_dependencies.py": "e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c"}
pins = {}


def check(ok, message):
    if not ok:
        raise ValueError(message)


def descriptor(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}


def read(name, expected=None):
    rel = PurePosixPath(name)
    check(str(rel) == name and not rel.is_absolute() and ".." not in rel.parts, "unsafe source path")
    check(rel.parts[0] in ("rocq", "verification"), "outside retained repository scope")
    path = ROOT
    for part in rel.parts:
        path = path / part
        check(not path.is_symlink(), "source symlink refused")
    raw = path.read_bytes()
    row = descriptor(raw)
    expected = expected or FROZEN.get(name)
    check(expected is None or row["sha256"] == expected, "frozen identity: " + name)
    check(name not in pins or pins[name] == row, "source changed: " + name)
    pins[name] = row
    return raw


def encode(value):
    return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()


def write(name, value):
    raw = encode(value)
    with (ROOT / name).open("xb") as stream:
        stream.write(raw)
    return descriptor(raw)


def functions(raw, names, namespace):
    selected = [node for node in ast.parse(raw).body if isinstance(node, ast.FunctionDef) and node.name in names]
    check({node.name for node in selected} == set(names), "exact pure function selection")
    exec(compile(ast.Module(body=selected, type_ignores=[]), "extracted-frozen-pure-functions", "exec"), namespace)


def assignments(raw, names):
    result = {}
    for node in ast.parse(raw).body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name) and node.targets[0].id in names:
            result[node.targets[0].id] = node.value
    check(set(result) == set(names), "exact source constant selection")
    return result


def expect_reject(function, *args):
    try:
        function(*args)
    except (RuntimeError, ValueError, KeyError):
        return
    raise ValueError("required pure rejection did not occur")


def main():
    raws = {path: read(path) for path in FROZEN}
    root = json.loads(raws[ROOT_REVIEW])
    check(root["source_review_passed"] is True and root["proof_acceptance"] is False, "typed source review scope")
    candidate = json.loads(raws[DEPENDENCIES])
    old = json.loads(raws[OLD_PLAN])
    reuse_record = json.loads(raws[REUSE])
    v8 = json.loads(raws[V8])
    check(all(value is None for value in v8["actual_anchors"].values()), "V8 input remains prospective")
    check(v8["compiler_launch_authorized"] is False, "V8 source is not launch authority")
    for ref in (v8["base_plan"], v8["concrete_recipe"]):
        prefix = str(ROOT) + "/"
        check(ref["path"].startswith(prefix), "retained reference outside source repository")
        read(ref["path"][len(prefix):], ref["sha256"])
    for path in ("verification/cloud/linux-toolchain-ready-v1.json",
                 "verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v8/CONTRACT.md",
                 "verification/cloud/evidence/run-persistent-string-promotion-guard-v6.py",
                 "verification/cloud/evidence/launch-persistent-string-promotion-actual-v6.py",
                 "verification/cloud/rocq_main_origin_certificate_v5.py",
                 "verification/cloud/review_rocq_main_extension.py", DOC, BASE + "/prepare_source.py",
                 BASE + "/initial-draft/prepare_source.py", BASE + "/initial-draft/manifest.json", BASE + "/source-history.json"):
        read(path)
    plan = {"schema": 1, "scope": "Reviewed F8/F9 conditional promotion and literal reset source closure; actual dependency and kernel checks pending",
            "module_count": len(candidate["modules"]), "order": candidate["order"], "targets": candidate["targets"],
            "modules": {name: {key: row[key] for key in ("path", "sha256", "imports")} for name, row in candidate["modules"].items()},
            "proof_acceptance": False, "full_port_complete": False}
    pure = {"re": re}
    functions(raws["verification/cloud/rocq_extend.py"], ("validate_plan", "select_reuse"), pure)
    order, modules, targets = pure["validate_plan"](plan)
    check(len(order) == 899 and sum(len(row["imports"]) for row in modules.values()) == 9082, "899 source closure")
    check(targets == ["AguaLArenaScratchResetTyped", "AguaLArenaNamePromotionReset"], "exact kernel target pair")
    for name, row in modules.items():
        read(row["path"], row["sha256"])
    old_names = set(old["modules"])
    check(len(old_names) == 694 and old_names <= set(modules), "694 subset membership")
    for name in old_names:
        check(all(old["modules"][name][key] == modules[name][key] for key in ("sha256", "imports")), "694 row differs: " + name)
    origin = reuse_record["origin_candidate_metadata"]
    check(len(origin) == 577 and not(set(reuse_record["excluded_original_modules"]) & set(modules)), "original583 omission scope")
    reused = pure["select_reuse"](origin, plan)
    independent_reuse = set()
    for name in order:
        prior = origin.get(name)
        if prior and prior["source_sha256"] == modules[name]["sha256"] and set(prior["imports"]) == set(modules[name]["imports"]) and set(modules[name]["imports"]) <= independent_reuse:
            independent_reuse.add(name)
    check(reused == independent_reuse == set(origin), "577 source metadata reuse candidates")
    fresh = [name for name in order if name not in reused]
    additional = [name for name in order if name not in old_names]
    check(len(fresh) == 322 and len(additional) == 205, "exact fresh/additional counts")
    source_pins = {name: row["sha256"] for name, row in modules.items()}
    # These definitions are pure. Never import the operational modules.
    policy_ns = {"linux_job": SimpleNamespace(GIB=1024 ** 3)}
    partial_ns = {"re": re}
    functions(raws["verification/cloud/rocq_partial.py"], ("anchor",), partial_ns)
    dependency_constants = assignments(raws["verification/cloud/rocq_dependencies.py"], ("PUSH", "WRITER"))
    lists = {key: ast.literal_eval(value) for key, value in dependency_constants.items()}
    policy_ns.update(partial=SimpleNamespace(anchor=partial_ns["anchor"]), ext=SimpleNamespace(fresh=SimpleNamespace(**lists)))
    constants = assignments(raws["verification/cloud/rocq_extend_partial_v3.py"], ("EXCEPTION", "LINUX_PENDING_SOURCE_PINS", "PROFILE"))
    for name, value in constants.items():
        policy_ns[name] = eval(compile(ast.Expression(value), "frozen-pure-policy-constant", "eval"), {"__builtins__": {}}, {})
    functions(raws["verification/cloud/rocq_extend_partial_v3.py"], ("runner_policy", "compile_policy", "resource_contract"), policy_ns)
    contract = policy_ns["resource_contract"]()
    check(contract == v8["resource_contract"], "unchanged reviewed resource policy")
    fresh_policy = {name: policy_ns["compile_policy"](name, modules[name]["sha256"]) for name in fresh}
    policy_counts = {}
    for row in fresh_policy.values():
        key = str(row["rss_cap_bytes"]) + "/" + str(row["timeout_seconds"])
        policy_counts[key] = policy_counts.get(key, 0) + 1
    prefix = "/workspace/.proof-native/opam/conleche-linux"
    build = "/workspace/.proof-native/linux-name-promotion-f8-f9-v1"
    certificate = "/workspace/.proof-native/linux-push-writer-partial583-v1/partial-result.json"
    certificate_sha = "66f46c735d8d13b1565851f8d26a5ce6fa25e976f2dcf450d5b5e37cc2102ec3"
    request = {"partial_result": certificate, "partial_result_sha256": certificate_sha,
               "plan": str(ROOT / PLAN), "source_pins": str(ROOT / PINS), "source_root": [],
               "prefix": prefix, "build": build, "compile_seconds": 300.0, "compile_rss_gib": 4.0,
               "audit_seconds": 3600.0, "audit_rss_gib": 4.0, "reserve_gib": 7.0, "resource_contract": contract}
    argv = ["python3", str(ROOT / "verification/cloud/rocq_extend_partial_v3.py")]
    for key in ("partial_result", "partial_result_sha256", "plan", "source_pins", "prefix", "build",
                "compile_seconds", "compile_rss_gib", "audit_seconds", "audit_rss_gib", "reserve_gib"):
        value = request[key]
        argv += ["--" + key.replace("_", "-"), str(int(value)) if isinstance(value, float) else value]
    # Exact frozen auditor argv parser under a lexical Path stub: no resolves or reads.
    auditor_raw = raws["verification/cloud/review_rocq_extension_v3.py"]
    parser_ns = {"CLOUD": ROOT / "verification/cloud", "partial": SimpleNamespace(resource_contract=lambda: contract),
                 "path_arg": lambda value, audit=None: Path(value), "fail": lambda message: (_ for _ in ()).throw(RuntimeError(message))}
    # Some set constants reference preceding constants; execute only these pure assignments in source order.
    selected_assignments = [node for node in ast.parse(auditor_raw).body if isinstance(node, ast.Assign) and
                            len(node.targets) == 1 and isinstance(node.targets[0], ast.Name) and node.targets[0].id in ("PARTIAL_KEYS", "FULL_KEYS", "NUMERIC", "BASE_KEYS")]
    exec(compile(ast.Module(body=selected_assignments, type_ignores=[]), "frozen-auditor-argv-constants", "exec"), parser_ns)
    functions(auditor_raw, ("parse_launch_argv",), parser_ns)
    parsed = parser_ns["parse_launch_argv"](argv, True)
    check(parsed == request and encode(parsed) == encode(request), "exact producer request bytes")
    checks = 1
    for mutation in (argv + ["--unknown", "x"], argv + ["--build", build], argv[:-1], ["python3", argv[1], "--plan", request["plan"]]):
        expect_reject(parser_ns["parse_launch_argv"], mutation, True)
        checks += 1
    bad_plan = json.loads(json.dumps(plan));bad_plan["order"] = list(reversed(order))
    expect_reject(pure["validate_plan"], bad_plan);checks += 1
    bad_plan = json.loads(json.dumps(plan));bad_plan["targets"] = ["X64Words"]
    expect_reject(pure["validate_plan"], bad_plan);checks += 1
    bad_origin = json.loads(json.dumps(origin));bad_origin[order[0]]["source_sha256"] = "0" * 64
    check(pure["select_reuse"](bad_origin, plan) != reused, "mismatched origin cannot retain all copies");checks += 1
    bad_plan = json.loads(json.dumps(plan));bad_plan["order"].append(order[0])
    expect_reject(pure["validate_plan"], bad_plan);checks += 1
    bad_plan = json.loads(json.dumps(plan));bad_plan["modules"][order[0]]["sha256"] = "bad"
    expect_reject(pure["validate_plan"], bad_plan);checks += 1
    bad_plan = json.loads(json.dumps(plan));bad_plan["modules"][order[0]]["imports"] = [order[-1]]
    expect_reject(pure["validate_plan"], bad_plan);checks += 1
    bad_plan = json.loads(json.dumps(plan));bad_plan["proof_acceptance"] = True
    expect_reject(pure["validate_plan"], bad_plan);checks += 1
    bad_origin = json.loads(json.dumps(origin));bad_origin[order[0]]["imports"] = ["UnboundSyntheticDependency"]
    check(order[0] not in pure["select_reuse"](bad_origin, plan), "wrong origin imports refuse reuse");checks += 1
    for name, digest in policy_ns["LINUX_PENDING_SOURCE_PINS"].items():
        check(policy_ns["compile_policy"](name, digest)["rss_cap_bytes"] == 1024 ** 3, "exact pending source policy")
        check(policy_ns["compile_policy"](name, "0" * 64)["rss_cap_bytes"] == 384 * 1024 ** 2, "nonmatching source retains historical cap")
        checks += 1
    exception = policy_ns["EXCEPTION"]
    check(policy_ns["compile_policy"](exception["module"], exception["source_sha256"])["rss_cap_bytes"] == 512 * 1024 ** 2, "exact core-growth exception")
    check(policy_ns["compile_policy"](exception["module"], "0" * 64)["rss_cap_bytes"] == 384 * 1024 ** 2, "core-growth exception does not generalize");checks += 1
    ready = json.loads(read("verification/cloud/linux-toolchain-ready-v1.json"))
    inventory = json.loads(raws["verification/cloud/linux-full-toolchain-inventory-v1.json"])
    tool_metadata = {name: inventory["sha256"]["bin/" + name] for name in ("coqc", "coqchk", "coqdep", "ocamlc")}
    actual_anchor_names = ["recovery_source_root_review", "recovery_gate", "successful_694_terminal_collection", "successful_694_result",
        "successful_694_full_auditor_report", "successful_694_independent_actual_review", "successful_694_root_acceptance",
        "new_recipe_independent_source_review", "new_recipe_root_source_review", "new_outer_guard_source_review", "new_outer_guard",
        "fresh_serial_absence_and_complete_history", "fresh_resources_and_disk", "fresh_python_and_runtime_identity",
        "fresh_original583_lineage_reverification", "root_one_shot_launch_admission", "actual_899_terminal_collection",
        "actual_899_result", "actual_899_identity", "actual_899_complete_auditor", "actual_899_independent_actual_review", "actual_899_root_acceptance"]
    prerequisites = {"actual_anchors": {name: None for name in actual_anchor_names},
        "every_anchor_requires_external_non_circular_authentication": True,
        "694_acceptance_required_but_no_694_object_reuse": True,
        "new_outer_guard_implementation_and_review_required": True,
        "existing_694_outer_is_not_a_899_launcher": True,
        "serial_lock_path_metadata_only": "/workspace/.proof-linux/proof.lock",
        "minimum_live_headroom_bytes": 11 * 1024 ** 3,
        "historical_minimum_disk_floor_bytes": 4 * 1024 ** 3,
        "899_disk_requirement_sufficiency_review": None,
        "899_memory_or_timeout_feasibility_proven": False,
        "refusal_or_failure_requires_preservation_and_separate_policy_review": True, **FLAGS}
    plan_desc = descriptor(encode(plan));pins_desc = descriptor(encode(source_pins));request_desc = descriptor(encode(request))
    recipe = {"schema": "name_promotion_f8_f9_serial_inert_source_recipe_v1", "ready": False,
        "command_argv": argv, "cwd": str(ROOT), "environment": {"PYTHONDONTWRITEBYTECODE": "1"},
        "driver_sha256": FROZEN["verification/cloud/rocq_extend_partial_v3.py"],
        "plan_sha256": plan_desc["sha256"], "source_pins_sha256": pins_desc["sha256"],
        "partial_certificate_sha256": certificate_sha,
        "source_modules": 899, "import_edges": 9082, "targets": targets, "expected_reuse": 577, "expected_compile": 322,
        "expected_request": {"path": BASE + "/expected-request.json", **request_desc},
        "resource_contract": contract, "fresh_policy_counts": policy_counts,
        "source_roots_repository_only": True, "generated_snapshots_not_current_lookup_acceptance": True,
        "all_original_receipts_objects_and_tools_must_be_reverified_by_frozen_producer": True,
        "reuse_of_any_completed_or_failed_extension_forbidden": True,
        "preservation_of_full_recursive_kernel_semantics": True,
        "prospective_694_source_plan": {"path": V8, **pins[V8]},
        "prerequisites": prerequisites,
        "auditor_template": {"path": "verification/cloud/review_rocq_extension_v3.py",
            "sha256": FROZEN["verification/cloud/review_rocq_extension_v3.py"],
            "result": build + "/partial-extension-result.json", "result_sha256": None, "identity_sha256": None,
            "request_sha256": request_desc["sha256"], "prefix": prefix,
            "launch_plan": RECIPE, "launch_plan_sha256": None,
            "full_original_stdout_stderr_and_terminal_required": True},
        "fresh_paths_inspected_or_created": False, "serial_slot_assigned": False, "outer_launcher_created": False, **FLAGS}
    census = {"source_modules": 899, "import_edges": 9082, "exact694_subset_rows": {n: modules[n] for n in order if n in old_names},
              "additional205_rows": {n: modules[n] for n in additional}, "additional205_in_order": additional,
              "original583_source_candidates": {n: origin[n] for n in order if n in reused},
              "excluded_original6": reuse_record["excluded_original_modules"], "fresh322_in_order": fresh,
              "fresh_policies": fresh_policy, "frozen_select_reuse_and_independent_derivation_agree": True,
              "current_origin_object_or_receipt_verified": False, **FLAGS}
    metadata = {"required_versions": ready["required_versions"], "source_archives_sha256": ready["source_archives_sha256"],
                "historical_prefix": ready["prefix"], "installed_inventory_descriptor": pins["verification/cloud/linux-full-toolchain-inventory-v1.json"],
                "installed_inventory_entries": len(inventory["sha256"]), "historical_tool_hashes": tool_metadata,
                "current_installation_or_python_observed": False, **FLAGS}
    anchors = []
    selections = {"verification/cloud/rocq_extend_partial_v3.py": ["compile_policy", "resource_contract", "verify_origin", "main"],
                  "verification/cloud/rocq_partial.py": ["verify_compiled_prefix", "verify_certificate"],
                  "verification/cloud/rocq_extend.py": ["verify_origin", "select_reuse"],
                  "verification/cloud/review_rocq_extension_v3.py": ["parse_launch_argv", "verify_completed_extension"],
                  "verification/cloud/linux_job.py": ["memory_sample"]}
    for path, names in selections.items():
        raw = raws[path];lines = raw.decode().splitlines(keepends=True)
        nodes = {node.name: node for node in ast.parse(raw).body if isinstance(node, ast.FunctionDef)}
        for name in names:
            node = nodes[name];span = "".join(lines[node.lineno - 1:node.end_lineno]).encode()
            anchors.append({"path": path, "name": name, "start_line": node.lineno, "end_line": node.end_lineno,
                            "source_sha256": pins[path]["sha256"], "span_sha256": descriptor(span)["sha256"]})
    authored = {}
    for path in (DOC, BASE + "/prepare_source.py", BASE + "/initial-draft/prepare_source.py",
                 BASE + "/initial-draft/manifest.json", BASE + "/source-history.json"):
        authored[path] = pins[path]
    for path, value in ((PLAN, plan), (PINS, source_pins), (BASE + "/expected-request.json", request),
                        (BASE + "/source-census.json", census), (BASE + "/prerequisites.json", prerequisites),
                        (BASE + "/source-anchors.json", {"anchors": anchors, **FLAGS}),
                        (BASE + "/toolchain-metadata.json", metadata), (RECIPE, recipe),
                        (BASE + "/pure-checks.json", {"groups_passed": checks, "scope": "source plan and synthetic metadata; no actual artifact validation",
                            "frozen_pure_functions_only": True, "auditor_path_stub_is_lexical_only": True, **FLAGS}),
                        (BASE + "/input-pins.json", {"files": pins, **FLAGS})):
        authored[path] = write(path, value)
    report = {"schema": "name_promotion_f8_f9_serial_source_preparation_v1", "existing_producer_and_auditor_reused_unchanged": True,
              "new_operational_launcher_or_generic_infrastructure": False, "one899_job_selected": True,
              "source_modules": 899, "source_edges": 9082, "identical694_subset": 694, "additional_rows": 205,
              "original_metadata_reuse_candidates": 577, "fresh_compiles_required": 322, "new_source_input_pins": len(pins),
              "pure_groups": checks, "fresh_policy_counts": policy_counts, "all_new_actual_anchors_null": True,
              "resource_sufficiency_not_assumed": True, "source_modules_changed": False, "independent_source_review_complete": False,
              "recipe": {"path": RECIPE, **authored[RECIPE]}, "failed_preparer_attempts": 0, **FLAGS}
    authored[REPORT] = write(REPORT, report)
    manifest = write(BASE + "/manifest.json", {"schema": "name_promotion_f8_f9_serial_source_manifest_v1", "files": authored, **FLAGS})
    for path, row in {**pins, **authored}.items():
        check(descriptor((ROOT / path).read_bytes()) == row, "source or output changed during preparation")
    freeze = write(BASE + "/freeze.json", {"schema": "name_promotion_f8_f9_serial_source_freeze_v1",
                    "manifest": {"path": BASE + "/manifest.json", **manifest}, "input_pins": len(pins),
                    "authored_members": len(authored), "pure_groups": checks, **FLAGS})
    print(json.dumps({"report": authored[REPORT], "recipe": authored[RECIPE], "manifest": manifest, "freeze": freeze,
                      "source_modules": 899, "source_edges": 9082, "additional_rows": 205, "reuse_candidates": 577,
                      "fresh_compiles": 322, "input_pins": len(pins), "pure_groups": checks, "fresh_policy_counts": policy_counts, **FLAGS}, sort_keys=True))


if __name__ == "__main__":
    main()
