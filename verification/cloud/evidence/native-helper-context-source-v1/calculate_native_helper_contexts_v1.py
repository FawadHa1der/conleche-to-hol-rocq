"""Read only pinned project source bytes; emit a source-context calculation.

No actual tool outputs, artifact registry, capability probe, audit, process,
lock, setup/depHash validator, or future staging tree is used.
"""
import sys
sys.dont_write_bytecode = True
import hashlib
import json
from pathlib import Path
import types

BASE = Path(__file__).resolve().parent
PINS = {
    "native_helper_artifact_contract_v2.py": "18bfac8d55c5d6bcacc35a387d743f16f82f7c84addf5a4995002d4fee081133",
    "native-helper-build-transition-source-plan-v1.json": "e793785913b20e63a24bfc11f158649bc6ffbbf7f59b9753d9a90b023bf635d6",
    "NATIVE_HELPER_BUILD_TRANSITION_DESIGN_V1.md": "04b377a4de0dd463cb78c05220ef4606befac5494c5102105ab8d740a3619270",
}
INVENTORIES = [
    ("conleche", "con-leche", "con-leche", "f088528b30af5e866ad998f6f78a4257b84cae267aa738c2b17aa9bf3a647c36"),
    ("conagua", "con-agua", "con-agua", "fdcb61b9a5433c409e8b70871ca791206855c9e514c558bd93ec33aae3e38e1b"),
    ("kraken", "con-agua/.lake/packages/Kraken", "kraken", "0d235d72f627ee4a6913f2b8f7c7cc501fe44e09b3c25a95ed8ed4ca95db96cb"),
]


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def load(name, path, raw):
    module = types.ModuleType(name)
    module.__file__ = str(path)
    sys.modules[name] = module
    exec(compile(raw, str(path), "exec"), module.__dict__)
    return module


def calculate():
    anchors, retained = {}, {}
    for path, expected in PINS.items():
        raw = (BASE/path).read_bytes()
        if digest(raw) != expected:
            raise ValueError("frozen control changed: " + path)
        anchors[path] = expected
        retained[path] = raw
    source = BASE / "native_helper_context_resolution_v1.py"
    raw = source.read_bytes()
    anchors[source.name] = digest(raw)
    anchors[Path(__file__).name] = digest(Path(__file__).read_bytes())
    catalog_api = load("selected_context_catalog", BASE / "native_helper_artifact_contract_v2.py",
                       retained["native_helper_artifact_contract_v2.py"])
    resolver = load("selected_context_resolver", source, raw)
    # Capability-dependent artifact construction is prohibited in this source task.
    def prohibited(*args, **kwargs):
        raise RuntimeError("artifact registry is outside context-calculation scope")
    catalog_api.artifact_registry = prohibited
    inputs, source_counts = {}, {}
    for key, rel, label, expected in INVENTORIES:
        path = BASE / "evidence/native-staging-v1" / (label + "-source-inventory.json")
        raw = path.read_bytes()
        if digest(raw) != expected:
            raise ValueError("source inventory changed")
        anchors[str(path)] = expected
        inventory = json.loads(raw)
        root = Path("/workspace/.proof-native/native-builds/v1") / rel
        inputs[key] = {"root": "STAGED/" + rel, "config": (root / "lakefile.toml").read_bytes(),
                       "inventory": inventory,
                       "sources": {p: (root / p).read_bytes() for p in inventory if p.endswith(".lean")}}
        source_counts[key] = len(inputs[key]["sources"])
    plan = json.loads(retained["native-helper-build-transition-source-plan-v1.json"])
    results = []
    for version, keys, phase in [("4.35.0", ["conleche"], "S1"),
                                 ("4.37.0-nightly-2026-10-20", ["conagua", "kraken"], "S3")]:
        catalog = catalog_api.Catalog(version, {k: inputs[k] for k in keys}, [])
        # findModules returns [] for these names. This is NOT a claim that an
        # installed artifact resolves them or that the compiler will succeed.
        local = {k[1] for k in catalog.modules}
        catalog.external = {n for m in catalog.modules.values() for n in m.imports if n not in local}
        template = next(p for p in plan["phase_templates"] if p["state"] == phase)
        project = template["project"]
        targets = []
        for name in template["target_names"]:
            if (project, name) in catalog.executables:
                kind = "executable"
            elif (project, catalog_api.dotted(name)) in catalog.libraries:
                kind = "library"
            else:
                kind = "module"
            targets.append((project, kind, name))
        result = resolver.resolve_contexts(catalog, targets)
        result["phase_pair"] = [phase, "S2" if phase == "S1" else "S4"]
        result["version"] = version
        result["catalog_module_count"] = len(catalog.modules)
        result["catalog_library_count"] = len(catalog.libraries)
        result["module_context_count"] = len(result["module_contexts"])
        result["nonlocal_import_resolution_claimed"] = False
        results.append(result)
    for path, expected in PINS.items():
        if digest((BASE/path).read_bytes()) != expected:
            raise ValueError("control changed during source calculation")
    if digest(source.read_bytes()) != anchors[source.name]:
        raise ValueError("resolver changed during source calculation")
    return {"schema": "native_helper_context_source_calculation_v1", "control_hashes": anchors,
            "source_file_counts": source_counts, "workspaces": results,
            "source_only": True, "actual_capability_observation": None,
            "actual_registry": None, "actual_staging_audit_build_or_lock": False,
            "runtime_acceptance": False, "full_port_complete": False}


if __name__ == "__main__":
    print(json.dumps(calculate(), sort_keys=True, indent=2))
