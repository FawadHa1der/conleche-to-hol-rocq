"""Isolated source fixtures; real process, lock, registry and file calls blocked."""
import sys
sys.dont_write_bytecode = True
import builtins
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch
import fcntl

HERE = Path(__file__).resolve().parent


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


path = HERE / "native_helper_artifact_contract_v2.py"
if hashlib.sha256(path.read_bytes()).hexdigest() != "18bfac8d55c5d6bcacc35a387d743f16f82f7c84addf5a4995002d4fee081133":
    raise RuntimeError("frozen V2 contract changed")
C = load("context_fixture_catalog", path)
R = load("context_fixture_resolver", HERE / "native_helper_context_resolution_v1.py")


def package(config, files):
    config = config.encode()
    files = {k: v.encode() for k, v in files.items()}
    inv = {k: hashlib.sha256(v).hexdigest() for k, v in files.items()}
    inv["lakefile.toml"] = hashlib.sha256(config).hexdigest()
    return {"root": "STAGED/" + hashlib.sha256(config).hexdigest()[:12],
            "config": config, "inventory": inv, "sources": files}


BASE = '''name="P"
[[lean_lib]]
name="A"
allowNonModules=true
[[lean_exe]]
name="run"
root="A.Main"
'''


class Tests(unittest.TestCase):
    def setUp(self):
        def forbidden(*args, **kwargs):
            raise AssertionError("real operation prohibited in pure fixture")
        self.patches = [patch.object(builtins, "open", forbidden), patch.object(Path, "open", forbidden),
                        patch.object(Path, "read_bytes", forbidden), patch.object(Path, "stat", forbidden),
                        patch.object(os, "stat", forbidden), patch.object(os, "scandir", forbidden),
                        patch.object(os, "fork", forbidden), patch.object(os, "system", forbidden),
                        patch.object(subprocess, "Popen", forbidden), patch.object(subprocess, "run", forbidden),
                        patch.object(fcntl, "flock", forbidden), patch.object(C, "artifact_registry", forbidden)]
        for p in self.patches:
            p.start()
        self.addCleanup(lambda: [p.stop() for p in reversed(self.patches)])

    def cat(self, config=BASE, files=None):
        return C.Catalog("4.35.0", {"p": package(config, files or {
            "A.lean": "module\nimport A.Base\n", "A/Base.lean": "module\n",
            "A/Main.lean": "module\nimport A.Base\n"})}, [("Init",)])

    def test_unique_executable_context(self):
        result = R.resolve_contexts(self.cat(), [("p", "module", "A"), ("p", "executable", "run")])
        self.assertEqual(len(result["module_contexts"]), 3)
        x = result["selected_executable_exclusions"][0]
        self.assertFalse(x["named_context_reachable"])
        self.assertFalse(x["selected_context"]["allowNonModules"])
        self.assertTrue(x["excluded_named_context"]["allowNonModules"])
        self.assertNotEqual(x["selected_context"]["extra_dependency_caption"], x["excluded_named_context"]["extra_dependency_caption"])

    def test_imported_executable_root_rejected(self):
        cat = self.cat(files={"A.lean": "module\nimport A.Main\n", "A/Main.lean": "module\n"})
        with self.assertRaisesRegex(R.ContextError, "multiple source-admissible contexts"):
            R.resolve_contexts(cat, [("p", "module", "A"), ("p", "executable", "run")])

    def test_library_enumeration_collision_rejected(self):
        config = BASE.replace('allowNonModules=true', 'allowNonModules=true\nglobs=["A.*"]')
        with self.assertRaisesRegex(R.ContextError, "multiple source-admissible contexts"):
            R.resolve_contexts(self.cat(config), [("p", "library", "A"), ("p", "executable", "run")])

    def test_shared_library_enumeration_collision_rejected(self):
        config = BASE.replace('allowNonModules=true', 'allowNonModules=true\nprecompileLibrary=true\nglobs=["A.*"]') + '\n[[lean_lib]]\nname="B"\n'
        files={"A.lean": "module\n", "A/Main.lean": "module\n", "B.lean": "module\nimport A\n"}
        with self.assertRaisesRegex(R.ContextError, "multiple source-admissible contexts"):
            R.resolve_contexts(self.cat(config, files), [("p", "module", "B"), ("p", "executable", "run")])

    def test_reverse_owner_with_prefix_overlap(self):
        config = BASE + '\n[[lean_lib]]\nname="Special"\nroots=["A.Special"]\n'
        files={"A.lean":"module\nimport A.Special\n", "A/Main.lean":"module\n", "A/Special.lean":"module\n"}
        result=R.resolve_contexts(self.cat(config, files), [("p", "library", "A")])
        row=next(r for r in result["module_contexts"] if r["key"][1]=="A.Special")
        self.assertEqual(row["context"], ["library", "p", "Special"])

    def test_reached_glob_override_collision_rejected(self):
        config=BASE.replace('allowNonModules=true','allowNonModules=true\nglobs=["A.*"]')+'\n[[lean_lib]]\nname="Special"\nroots=["A.Special"]\n'
        files={"A.lean":"module\nimport A.Special\n", "A/Main.lean":"module\n", "A/Special.lean":"module\n"}
        with self.assertRaisesRegex(R.ContextError,"multiple source-admissible contexts"):
            R.resolve_contexts(self.cat(config,files),[("p","library","A")])

    def test_cross_package_provider_collision(self):
        cfg='name="Q"\n[[lean_lib]]\nname="Different"\nroots=["A"]\n'
        cat=C.Catalog("4.35.0",{"p":package(BASE,{"A.lean":"module\n","A/Main.lean":"module\n"}),
                                "q":package(cfg,{"A.lean":"module\n"})},[("Init",)])
        with self.assertRaisesRegex(R.ContextError,"ambiguous local module providers"):
            R.resolve_contexts(cat,[("p","module","A")])

    def test_explicit_module_alias_fails_closed(self):
        with self.assertRaisesRegex(R.ContextError,"aliases executable root"):
            R.resolve_contexts(self.cat(),[("p","module","A.Main")])

    def test_unknown_import_fails_closed(self):
        cat=self.cat(files={"A.lean":"module\nimport Missing\n","A/Main.lean":"module\n"})
        with self.assertRaisesRegex(R.ContextError,"unresolved"):
            R.resolve_contexts(cat,[("p","module","A")])

    def test_module_cycle_fails_closed(self):
        cat=self.cat(files={"A.lean":"module\nimport A.Base\n","A/Base.lean":"module\nimport A\n","A/Main.lean":"module\n"})
        with self.assertRaisesRegex(R.ContextError,"cyclic"):
            R.resolve_contexts(cat,[("p","module","A")])

    def test_target_permutation_does_not_change_unique_contexts(self):
        targets=[("p","module","A"),("p","executable","run")]
        a=R.resolve_contexts(self.cat(),targets);b=R.resolve_contexts(self.cat(),list(reversed(targets)))
        self.assertEqual([(r["key"],r["context"]) for r in a["module_contexts"]],
                         [(r["key"],r["context"]) for r in b["module_contexts"]])
        self.assertFalse(a["actual_registry_instantiated"])
        self.assertIsNone(a["actual_capability"])

    def test_unsupported_target_controls_rejected(self):
        cat=self.cat(BASE.replace('root="A.Main"','root="A.Main"\nsrcDir="other"'))
        with self.assertRaisesRegex(R.ContextError,"unselected executable controls"):
            R.resolve_contexts(cat,[("p","executable","run")])

    def test_missing_later_owner_never_falls_back(self):
        config='name="P"\n[[lean_lib]]\nname="Earlier"\nroots=["A"]\n[[lean_lib]]\nname="Later"\nsrcDir="other"\nroots=["A"]\n'
        with self.assertRaisesRegex(R.ContextError,"configured owner source missing"):
            R.resolve_contexts(self.cat(config,{"A.lean":"module\n"}),[("p","module","A")])

    def test_missing_config_owned_import_is_not_external(self):
        config='name="P"\n[[lean_lib]]\nname="A"\n'
        cat=self.cat(config,{"A.lean":"module\nimport A.Missing\n"})
        cat.external.add(("A","Missing"))
        with self.assertRaisesRegex(R.ContextError,"configured owner source missing"):
            R.resolve_contexts(cat,[("p","module","A")])

    def test_profile_flags_require_exact_booleans(self):
        for field in ["allowNonModules","requiresModuleSystem","allowImportAll"]:
            config=BASE.replace('allowNonModules=true',field+'="not-a-bool"')
            with self.subTest(field=field),self.assertRaisesRegex(R.ContextError,"primitive boolean required"):
                R.resolve_contexts(self.cat(config),[("p","module","A")])

    def test_selected_name_captions(self):
        self.assertEqual(R.render_selected_name("con-leche"),"«con-leche»")
        self.assertEqual(R.render_selected_name("e2e-ref"),"«e2e-ref»")
        self.assertEqual(R.render_selected_name("ConAgua"),"ConAgua")
        self.assertEqual(R.render_selected_name("A.B"),"A.B")
        with self.assertRaisesRegex(R.ContextError,"unselected Name rendering"):
            R.render_selected_name("A.e2e-ref")


if __name__ == "__main__":
    unittest.main()
