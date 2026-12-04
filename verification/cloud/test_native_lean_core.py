#!/usr/bin/env python3
"""Synthetic core-worker integrity checks; never execute Lean or a C compiler."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

SOURCE = Path(__file__).with_name("build_native_lean_core.py")
SPEC = importlib.util.spec_from_file_location("native_core", SOURCE)
WORKER = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(WORKER)


class Guards(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="native-core-test-")
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)

    def test_ambient_overrides_rejected(self):
        for name in ("LD_PRELOAD", "LEAN_CC", "LAKE_CACHE_DIR", "CON_LECHE_TESTS", "CA_PINS", "MAKEFILES", "GIT_CONFIG_COUNT"):
            with self.subTest(name=name), self.assertRaisesRegex(RuntimeError, "override"):
                WORKER.reject_overrides({name: "untrusted"})

    def test_minimal_environment_does_not_inherit(self):
        with patch.dict(os.environ, {"SYNTHETIC_SECRET": "not-for-child", "LEAN_CC": "bad"}):
            result = WORKER.build_environment(self.root / "dist", self.root / "out", self.root / "cc")
        self.assertNotIn("SYNTHETIC_SECRET", result)
        self.assertNotIn("LEAN_CC", result)
        self.assertEqual(result["CLANG_NO_DEFAULT_CONFIG"], "1")
        self.assertEqual(result["LEAN_NUM_THREADS"], "1")
        self.assertEqual(result["LAKE_RESTORE_ARTIFACTS"], "false")

    def test_wrapper_exact_argv_with_spaces(self):
        prefix = self.root / "fake distribution"
        (prefix / "bin").mkdir(parents=True)
        fake = prefix / "bin/clang"
        fake.write_text("#!" + sys.executable + "\nimport json,sys\nprint(json.dumps(sys.argv[1:]))\n")
        fake.chmod(0o700)
        wrapper = self.root / "cc"
        WORKER.compiler_wrapper(prefix, wrapper)
        arguments = ["one argument", "", "literal$`text`", "a\nb", 'quote"here', "*.c"]
        result = subprocess.check_output([str(wrapper), *arguments], text=True)
        self.assertEqual(json.loads(result), ["--no-default-config", "-isystem", str(prefix / "include/clang"), *arguments])

    def test_source_extra_ignored_file_and_edit_revert(self):
        project = self.root / "project"
        project.mkdir()
        source = project / "Main.lean"
        source.write_text("example : True := True.intro\n")
        inventory = {"Main.lean": WORKER.sha(source)}
        profile = {"source_count": 1, "commit": "pin", "origin": "https://example.invalid/source"}
        def fake_git(_, *args):
            return {"rev-parse": b"pin\n", "remote": b"https://example.invalid/source\n", "status": b"", "ls-files": b"Main.lean\0"}[args[0]]
        with patch.object(WORKER, "git", fake_git):
            before = WORKER.verify_source(project, inventory, profile)
            extra = project / "ignored.lean"
            extra.write_text("axiom forged : False\n")
            with self.assertRaisesRegex(RuntimeError, "untracked/ignored"):
                WORKER.verify_source(project, inventory, profile)
            extra.unlink()
            original = source.read_bytes()
            source.write_text("different\n")
            source.write_bytes(original)
            after = WORKER.verify_source(project, inventory, profile)
            self.assertNotEqual(before["metadata_sha256"], after["metadata_sha256"])

    def test_source_symlink_parent_rejected(self):
        outside = self.root / "outside"
        outside.mkdir()
        (outside / "file").write_text("same bytes")
        root = self.root / "root"
        root.mkdir()
        (root / "alias").symlink_to(outside, target_is_directory=True)
        with self.assertRaisesRegex(RuntimeError, "Symlinked"):
            WORKER.file_inventory(root)

    def test_freshness_rejects_stale_main_and_dependency_outputs(self):
        project = self.root / "project"
        project.mkdir()
        WORKER.require_fresh(project, "conleche")
        (project / ".lake/packages/Kraken").mkdir(parents=True)
        WORKER.require_fresh(project, "conagua")
        with self.assertRaisesRegex(RuntimeError, "con-leche"):
            WORKER.require_fresh(project, "conleche")
        (project / ".lake/packages/Kraken/.lake").mkdir()
        with self.assertRaisesRegex(RuntimeError, "Kraken"):
            WORKER.require_fresh(project, "conagua")

    def test_shared_cache_even_logs_requires_fresh_attempt(self):
        project = self.root / "project"
        (project / "_tmp/lake-cache-v2/logs").mkdir(parents=True)
        with self.assertRaisesRegex(RuntimeError, "shared Lake cache"):
            WORKER.require_fresh(project, "conleche")

    def test_dangling_cache_and_work_root_symlinks_rejected(self):
        project = self.root / "project"
        project.mkdir()
        (project / "_tmp").symlink_to(self.root / "elsewhere", target_is_directory=True)
        with self.assertRaisesRegex(RuntimeError, "Symlinked"):
            WORKER.require_fresh(project, "conleche")
        (project / "_tmp").unlink()
        package = project / ".lake/packages/Kraken"
        package.mkdir(parents=True)
        (package / ".lake").symlink_to(self.root / "absent", target_is_directory=True)
        with self.assertRaisesRegex(RuntimeError, "Symlinked"):
            WORKER.require_fresh(project, "conagua")

    def test_exact_default_globs_and_executable(self):
        config = {"defaultTargets": ["Lib", "run"], "lean_lib": [{"name": "Lib", "srcDir": "vendor/src", "globs": ["A.*", "B.+"]}],
                  "lean_exe": [{"name": "run", "root": "Main"}]}
        inventory = dict.fromkeys(["vendor/src/A.lean", "vendor/src/A/B.lean", "vendor/src/B.lean", "vendor/src/B/C.lean", "Main.lean"], "digest")
        result = WORKER.expected_targets(config, inventory, ["Lib", "run"])
        self.assertEqual(result["modules"], ["A", "A.B", "B.C", "Main"])
        self.assertIn("bin/run", result["required_files"])
        with self.assertRaisesRegex(RuntimeError, "default targets"):
            WORKER.expected_targets(config, inventory, ["Lib"])

    def test_tool_extra_library_rejected(self):
        native = self.root / "native"
        prefix = native / "lean/dist"
        (prefix / "lib").mkdir(parents=True)
        known = prefix / "lib/known"
        known.write_bytes(b"known")
        inventory = {"dist/lib/known": {"sha256": WORKER.sha(known), "size": 5}}
        profile = {"directory": "dist", "archive_sha": "archive", "tool_inventory_sha": "inventory", "tool_count": 1}
        installed = {"distributions": {"test": {"path": str(prefix), "archive_sha256": "archive", "inventory_sha256": "inventory", "inventory_entries": 1}}}
        WORKER.verify_distribution(native, "test", profile, inventory, installed)
        (prefix / "lib/injected").write_bytes(b"not covered")
        with self.assertRaisesRegex(RuntimeError, "unexpected"):
            WORKER.verify_distribution(native, "test", profile, inventory, installed)

    def test_missing_target_and_synthetic_trace(self):
        project = self.root / "project"
        build = project / ".lake/build/lib/lean"
        build.mkdir(parents=True)
        expected = {"required_files": ["lib/lean/A.olean"]}
        result = WORKER.inspect_outputs(project, expected, "conleche")
        self.assertEqual(result["missing_expected_files"], expected["required_files"])
        (build / "A.olean").write_bytes(b"synthetic test bytes, not an olean")
        (build / "A.trace").write_text(json.dumps({"schemaVersion": "2025-09-10", "synthetic": True,
                                                  "log": [], "depHash": "0123456789abcdef", "inputs": [], "outputs": {}}))
        with self.assertRaisesRegex(RuntimeError, "synthetic"):
            WORKER.inspect_outputs(project, expected, "conleche")

    def test_empty_trace_is_not_fresh_build_evidence(self):
        project = self.root / "project"
        build = project / ".lake/build/lib/lean"
        build.mkdir(parents=True)
        (build / "A.olean").write_bytes(b"not real compiler output")
        (build / "A.trace").write_text("{}")
        with self.assertRaisesRegex(RuntimeError, "trace schema"):
            WORKER.inspect_outputs(project, {"required_files": ["lib/lean/A.olean"]}, "conleche")

    def test_empty_manifest_rejects_new_package(self):
        project = self.root / "project"
        (project / ".lake/packages/Unexpected").mkdir(parents=True)
        with self.assertRaisesRegex(RuntimeError, "acquired dependencies"):
            WORKER.inspect_outputs(project, {"required_files": []}, "conleche")

    def test_unguarded_worker_fails_before_any_build(self):
        repository, proof = self.root / "repository", self.root / "proof"
        repository.mkdir()
        proof.mkdir()
        output = proof / "native-core-attempts/rejected"
        result = subprocess.run([sys.executable, "-I", str(SOURCE), "--phase", "conleche", "--repository", str(repository),
                                 "--proof-root", str(proof), "--output", str(output)], capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        record = json.loads((output / "phase.json").read_text())
        self.assertEqual(record["status"], "failed")
        self.assertIn("reviewed Linux job runner", record["error"])
        self.assertEqual(record["commands"], [])
        self.assertTrue((output / "artifacts.json").exists())

    def test_parent_contract_mocked_proc_and_duplicate_policy(self):
        repository = self.root / "repository"
        repository.mkdir()
        output = self.root / "out"
        lock = self.root / ".proof-linux/proof.lock"
        lock.parent.mkdir()
        lock.write_bytes(b"")  # Not opened with flock; actual shared job lock is untouched.
        runner = self.root / "synthetic-runner.py"
        runner.write_text("# synthetic runner identity only\n")
        fake_pid = 12345
        arguments = [sys.executable, "-I", str(runner), "--cwd", str(repository), "--evidence", str(self.root / "outer"),
                     "--timeout", "600", "--rss-gib", "8", "--reserve-gib", "7", "--lock", str(lock),
                     "--input", str(runner), "--input", str(Path(sys.executable).resolve()),
                     "--output", str(output / "phase.json"), "--output", str(output / "artifacts.json"), "--", "worker"]
        info = lock.stat()
        locks = f"1: FLOCK ADVISORY WRITE {fake_pid} {os.major(info.st_dev):x}:{os.minor(info.st_dev):x}:{info.st_ino} 0 EOF\n"
        original_bytes, original_text = Path.read_bytes, Path.read_text
        def read_bytes(path):
            if str(path) == f"/proc/{fake_pid}/cmdline":
                return b"\0".join(os.fsencode(value) for value in arguments) + b"\0"
            return original_bytes(path)
        def read_text(path, *args, **kwargs):
            return locks if str(path) == "/proc/locks" else original_text(path, *args, **kwargs)
        with patch.object(WORKER.os, "getppid", return_value=fake_pid), patch.object(WORKER, "RUNNER_SHA", WORKER.sha(runner)), \
                patch.object(Path, "read_bytes", read_bytes), patch.object(Path, "read_text", read_text):
            self.assertEqual(WORKER.parent_runner_contract(repository, output, [])["reserve_gib"], 7)
            arguments[arguments.index("--"):arguments.index("--")] = ["--reserve-gib", "2"]
            with self.assertRaisesRegex(RuntimeError, "Duplicate runner"):
                WORKER.parent_runner_contract(repository, output, [])
            arguments[arguments.index("--") - 2:arguments.index("--")] = ["--reserve-gib=2"]
            with self.assertRaisesRegex(RuntimeError, "canonical full"):
                WORKER.parent_runner_contract(repository, output, [])
            arguments[arguments.index("--") - 1] = "--reserve-g=2"
            with self.assertRaisesRegex(RuntimeError, "canonical full"):
                WORKER.parent_runner_contract(repository, output, [])


if __name__ == "__main__":
    unittest.main()
