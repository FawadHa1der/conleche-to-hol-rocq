"""Independent V2 pure fixtures; all 11 V1 cases retained plus sidecar repair cases.

The 23 arithmetic vectors were recovered independently from pinned C++ source,
before the implementation under test existed. Provenance:
evidence/lean-runtime-hash-sources-v1/hash-algorithm-source-notes.json
SHA256 1e0f0bf60103a4395cb9d887351db8475e0271589b9b3ebf1ab4bbb46a4b7d5d.
They are source-translated arithmetic expectations, not Lean execution results.
"""
import copy
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import sys
import unittest
from unittest import mock

sys.dont_write_bytecode = True
SOURCE = Path(__file__).resolve().with_name("native_helper_artifact_contract_v2.py")
EXPECTED_SUBJECT_SHA256 = "18bfac8d55c5d6bcacc35a387d743f16f82f7c84addf5a4995002d4fee081133"
SOURCE_BYTES = SOURCE.read_bytes()
if hashlib.sha256(SOURCE_BYTES).hexdigest() != EXPECTED_SUBJECT_SHA256:
    raise RuntimeError("independent V2 fixtures require the exact reviewed source bytes")
SPEC = importlib.util.spec_from_file_location("independent_helper_artifact_v2_subject", SOURCE)
c = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = c
exec(compile(SOURCE_BYTES, str(SOURCE), "exec"), c.__dict__)

# input bytes, runtime Murmur64A, Lake binary hash, optional distinct text hash.
VECTORS = (
    ("", "89133354f2041b41", "21c42906adea99f5", None),
    ("61", "dce594566b8c31f5", "6ccb214a796350f7", None),
    ("610062", "c9ff4485e74fcb3d", "c8ade82a48ed4aff", None),
    ("ffffffffffffffffff", "15390abd53a2d390", "c93d618c85d6db86", "invalid"),
    ("c3a9ceb1f09f9880", "2db8651d6956b7ad", "469d618eb2023476", None),
    ("610d0a620d0a", "5499c7081889c201", "c4253613f98636dd", "08ff5a6afd0c9f50"),
    ("610a620a", "40d87eb332d0b63b", "08ff5a6afd0c9f50", None),
    ("610d62", "5c8c28b300c1fb3d", "5100323bced7701d", None),
    ("00", "0d5d347e79e917ea", "0a3709df87e5625c", None),
    ("0001", "f9b8afe08888075f", "e039532757d42a54", None),
    ("000102", "5d220a938cefc2c3", "9b82fdb246124522", None),
    ("00010203", "2519fd121982964d", "a44fed7f57e157f2", None),
    ("0001020304", "2dc8da9721c241aa", "913d11b4c29c6fa5", None),
    ("000102030405", "515d9da7067b73d1", "28b67d595ea92a02", None),
    ("00010203040506", "092e2d4615951e77", "725dd4843e484a54", None),
    ("0001020304050607", "2032e4c88fab0b54", "930573a54016898a", None),
    ("000102030405060708", "05f2c11669dfc8b6", "45f8d19fb1c07657", None),
    ("000102030405060708090a0b0c0d0e", "503127e5fde6d130", "3b0d0f52b73a4042", None),
    ("000102030405060708090a0b0c0d0e0f", "f258932c13bbc6bd", "53dbe9afa39431d9", None),
    ("000102030405060708090a0b0c0d0e0f10", "f92bbb96487cf411", "95017cb4a08e5192", None),
    ("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e", "9307300b229a4023", "b887f2f6ad019044", None),
    ("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f", "3320e466f115a77d", "5ab0a6173bb786ac", None),
    ("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20", "afd4e4a952858c49", "fced162c3480e0ef", None),
)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def row(config, sources):
    return {"root": "stage/p", "config": config, "sources": sources,
            "inventory": {"lakefile.toml": digest(config), **{p: digest(b) for p, b in sources.items()}}}


def observed(files, prior=None):
    """Synthetic inode/stat observations constructed without subject helpers."""
    prior = prior or {}
    dirs = set()
    for path in files:
        parts = path.split("/")
        dirs.update("/".join(parts[:i]) for i in range(1, len(parts)))
    result = {}
    unused_ino = max((n["ino"] for n in prior.values()), default=100) + 1
    for path in sorted(set(files) | dirs):
        is_file = path in files
        entry = {"kind": "file" if is_file else "dir", "dev": 17,
                 "ino": prior[path]["ino"] if path in prior else unused_ino,
                 "mode": 0o644 if is_file else 0o755,
                 "nlink": 1 if is_file else 2 + sum(p.rsplit("/", 1)[0] == path for p in dirs if "/" in p),
                 "size": len(files[path]) if is_file else 4096,
                 "mtime_ns": 1234, "ctime_ns": 1234,
                 "sha256": digest(files[path]) if is_file else None}
        unused_ino += 1
        if path in prior:
            entry["mtime_ns"] = prior[path]["mtime_ns"]
            entry["ctime_ns"] = prior[path]["ctime_ns"]
            if not is_file and any(p.startswith(path + "/") for p in set(files) - set(prior)):
                entry["mtime_ns"] += 1
                entry["ctime_ns"] += 1
        result[path] = entry
    return result


def simple_fixture():
    config = b'name="Pkg"\n[[lean_lib]]\nname="Single"\n'
    source = b"prelude\ndef tiny := 1\n"
    package = row(config, {"Single.lean": source})
    catalog = c.Catalog("4.35.0", {"p": package}, [])
    model = c.artifact_registry(catalog, [("p", "library", "Single")], {"p": False})
    before_bytes = {"stage/p/lakefile.toml": config, "stage/p/Single.lean": source,
                    "stage/p/.git/HEAD": b"synthetic detached head\n", "control/anchor.json": b"{}"}
    after_bytes = dict(before_bytes)
    # Explicit expected paths and descriptors, independent of the returned registry.
    for path in ("lib/lean/Single.olean", "lib/lean/Single.ilean", "ir/Single.c"):
        full = "stage/p/.lake/build/" + path
        after_bytes[full] = b"a"
        after_bytes[full + ".hash"] = b"6ccb214a796350f7"
    after_bytes["stage/p/.lake/build/ir/Single.setup.json"] = b"{}"
    trace = {"schemaVersion": "2025-09-10", "synthetic": False,
             "depHash": "0123456789abcdef", "inputs": [["synthetic source", "fedcba9876543210"]],
             "log": [], "outputs": {"m": False, "o": ["6ccb214a796350f7.olean"],
                                      "i": "6ccb214a796350f7.ilean", "c": "6ccb214a796350f7.c"}}
    after_bytes["stage/p/.lake/build/lib/lean/Single.trace"] = json.dumps(trace).encode()
    before = observed(before_bytes)
    after = observed(after_bytes, before)
    return catalog, model, before, after, before_bytes, after_bytes


class IndependentPureFixtures(unittest.TestCase):
    def setUp(self):
        self.patches = []
        for target in ("subprocess.Popen", "subprocess.run", "subprocess.call", "subprocess.check_call",
                       "subprocess.check_output", "os.system", "os.fork", "os.forkpty", "os.posix_spawn",
                       "os.posix_spawnp", "os.kill", "os.waitpid", "fcntl.flock", "fcntl.lockf",
                       "builtins.open", "io.open", "os.open", "os.stat", "os.lstat", "os.scandir",
                       "os.listdir", "os.walk", "os.readlink"):
            patcher = mock.patch(target, side_effect=AssertionError("forbidden actual operation: " + target))
            patcher.start()
            self.patches.append(patcher)

    def tearDown(self):
        for patcher in reversed(self.patches):
            patcher.stop()

    def transition(self, fixture, phase="build"):
        cat, model, before, after, oldbytes, newbytes = fixture
        return c.validate_transition(cat, model, phase, before, after, oldbytes, newbytes)

    def rejects(self, fn):
        with self.assertRaises(c.ContractError):
            fn()

    def test_all_23_independent_source_hash_vectors(self):
        self.assertEqual(len(VECTORS), 23)
        for raw, runtime, binary, text in VECTORS:
            with self.subTest(input_hex=raw):
                data = bytes.fromhex(raw)
                self.assertEqual(f"{c.lean_byte_hash(data):016x}", runtime)
                self.assertEqual(c.lake_hash(data), binary)
                if text == "invalid":
                    with self.assertRaises(UnicodeError):
                        c.lake_hash(data, text=True)
                else:
                    self.assertEqual(c.lake_hash(data, text=True), text or binary)

    def test_foreign_library_fixed_point_excludes_returning_native_object(self):
        config = (b'name="Pkg"\n[[lean_lib]]\nname="L"\nroots=["A"]\nprecompileLibrary=true\n'
                  b'[[lean_lib]]\nname="Foreign"\nroots=["B"]\n'
                  b'[[lean_lib]]\nname="Entry"\nroots=["Q"]\n')
        for direct in (False, True):
            with self.subTest(direct_same_library_edge=direct):
                sources = {"A.lean": b"prelude\nimport B\n" + (b"import A.C\n" if direct else b""),
                           "B.lean": b"prelude\nimport A.C\n", "A/C.lean": b"prelude\n",
                           "Q.lean": b"prelude\nimport A\n"}
                cat = c.Catalog("4.35.0", {"p": row(config, sources)}, [])
                model = c.artifact_registry(cat, [("p", "module", "Q")], {"p": False})
                self.assertIn("stage/p/.lake/build/lib/libPkg_L.so", model["artifacts"])
                self.assertIn("stage/p/.lake/build/lib/libPkg_Foreign.so", model["artifacts"])
                self.assertIn("stage/p/.lake/build/lib/lean/A/C.olean", model["artifacts"])
                self.assertEqual("stage/p/.lake/build/ir/A/C.c.o.export" in model["artifacts"], direct)

    def test_valid_explicit_fixture_has_only_pure_acceptance(self):
        result = self.transition(simple_fixture())
        self.assertIs(result["pure_transition_valid"], True)
        for key in ("actual_evidence_authenticated", "runtime_acceptance", "proof_acceptance", "full_port_complete"):
            self.assertIs(result[key], False)

    def test_unchanged_unknown_and_stale_predecessor_files_rejected(self):
        for suffix in (".lake/config/0/lakefile.olean", ".lake/build/old.olean", "_tmp/lake-cache-v2/outputs/map.json",
                       "_tmp/lake-cache-v2/artifacts/stale.bin", "unexpected.txt"):
            with self.subTest(path=suffix):
                cat, model, _, _, oldbytes, newbytes = simple_fixture()
                path = "stage/p/" + suffix
                oldbytes[path] = newbytes[path] = b"unchanged stale content"
                before = observed(oldbytes)
                after = observed(newbytes, before)
                self.rejects(lambda: self.transition((cat, model, before, after, oldbytes, newbytes)))

    def test_cold_empty_build_directory_is_not_inherited(self):
        cat, model, before, after, oldbytes, newbytes = simple_fixture()
        for path in ("stage/p/.lake", "stage/p/.lake/build"):
            before[path] = copy.deepcopy(after[path])
        self.rejects(lambda: self.transition((cat, model, before, after, oldbytes, newbytes)))

    def test_directory_link_count_and_identity_deltas_rejected(self):
        for field, delta in (("nlink", 1), ("nlink", -1), ("ino", 1), ("dev", 1), ("mode", -1)):
            with self.subTest(field=field, delta=delta):
                fixture = list(simple_fixture())
                fixture[3]["stage/p"][field] += delta
                self.rejects(lambda: self.transition(fixture))

    def test_freshness_preserves_all_existing_inode_identities(self):
        cat, model, _, after, _, data = simple_fixture()
        self.transition((cat, model, after, copy.deepcopy(after), data, dict(data)), "freshness")
        targets = ("stage/p/Single.lean", "stage/p/.git/HEAD", "control/anchor.json",
                   "stage/p/.lake/build/lib/lean/Single.olean", "stage/p/.lake/build/lib/lean/Single.olean.hash")
        for path in targets:
            with self.subTest(path=path):
                later = copy.deepcopy(after)
                later[path]["ino"] += 10000
                self.rejects(lambda: self.transition((cat, model, after, later, data, dict(data)), "freshness"))
        later = copy.deepcopy(after)
        a, b = targets[0], targets[1]
        later[a]["ino"], later[b]["ino"] = later[b]["ino"], later[a]["ino"]
        self.rejects(lambda: self.transition((cat, model, after, later, data, dict(data)), "freshness"))

    def test_freshness_sidecar_timestamp_only_change_is_narrow(self):
        cat, model, _, after, _, data = simple_fixture()
        path = "stage/p/.lake/build/lib/lean/Single.olean.hash"
        later = copy.deepcopy(after)
        later[path]["mtime_ns"] += 3
        later[path]["ctime_ns"] += 3
        self.transition((cat, model, after, later, data, dict(data)), "freshness")
        for field, value in (("nlink", 2), ("kind", "symlink"), ("size", 99)):
            with self.subTest(field=field):
                invalid = copy.deepcopy(later)
                invalid[path][field] = value
                self.rejects(lambda: self.transition((cat, model, after, invalid, data, dict(data)), "freshness"))

    def test_capability_cannot_be_inferred_or_coerced(self):
        cat, model, *_ = simple_fixture()
        for caps in ({}, {"p": None}, {"p": 0}, {"p": 1}, {"p": "false"}, {"p": False, "other": False}):
            with self.subTest(capabilities=caps):
                self.rejects(lambda: c.artifact_registry(cat, model["targets"], caps))

    def test_numeric_overflow_rejected_in_nested_setup_and_trace(self):
        for payload in (b'{"x":1e999}', b'{"x":[{"y":-1e999}]}', b'{"x":NaN}', b'{"x":Infinity}'):
            with self.subTest(payload=payload):
                self.rejects(lambda: c.strict_json(payload))
        cat, model, before, _, oldbytes, newbytes = simple_fixture()
        newbytes["stage/p/.lake/build/ir/Single.setup.json"] = b'{"nested":[1e999]}'
        self.rejects(lambda: self.transition((cat, model, before, observed(newbytes, before), oldbytes, newbytes)))
        cat, model, before, _, oldbytes, newbytes = simple_fixture()
        trace_path = "stage/p/.lake/build/lib/lean/Single.trace"
        newbytes[trace_path] = newbytes[trace_path].replace(b'"log": []', b'"log": [{"line": 1e999}]')
        self.rejects(lambda: self.transition((cat, model, before, observed(newbytes, before), oldbytes, newbytes)))
        self.assertEqual(c.strict_json(b'{"x":1.25e2}'), {"x": 125.0})

    def test_guards_block_process_lock_and_filesystem_operations(self):
        import fcntl
        import os
        import subprocess
        for operation in (lambda: subprocess.run(["not-a-real-command"]), os.fork,
                          lambda: fcntl.flock(99, fcntl.LOCK_EX), lambda: open("not-a-file"),
                          lambda: io.open("not-a-file"), lambda: os.stat("not-a-file")):
            with self.assertRaisesRegex(AssertionError, "forbidden actual operation"):
                operation()


    def missing_sidecars_fixture(self, missing):
        cat, model, _, complete, _, complete_bytes = simple_fixture()
        before_bytes = {p: b for p, b in complete_bytes.items() if p not in missing}
        before = observed(before_bytes, complete)
        after = observed(complete_bytes, before)
        return cat, model, before, after, before_bytes, complete_bytes

    def test_v2_creates_each_missing_hash_and_all_hashes(self):
        paths = ["stage/p/.lake/build/lib/lean/Single.olean.hash",
                 "stage/p/.lake/build/lib/lean/Single.ilean.hash",
                 "stage/p/.lake/build/ir/Single.c.hash"]
        for missing in ([path] for path in paths):
            with self.subTest(missing=missing):
                fx = self.missing_sidecars_fixture(missing)
                result = self.transition(fx, "freshness")
                self.assertEqual(result["new_files"], missing)
                self.assertEqual(result["changed_metadata_files"], [])
                for path in set(fx[2]) & set(fx[3]):
                    if fx[2][path]["kind"] == "file":
                        self.assertEqual(fx[2][path], fx[3][path])
        fx = self.missing_sidecars_fixture(paths)
        result = self.transition(fx, "freshness")
        self.assertEqual(result["new_files"], sorted(paths))
        for key in ("setup_semantics_validated", "trace_dependency_hash_recomputed", "warnings_accepted",
                    "actual_evidence_authenticated", "runtime_acceptance", "proof_acceptance", "full_port_complete"):
            self.assertIs(result[key], False)
        cat, model, before, after, oldbytes, newbytes = fx
        self.rejects(lambda: c.validate_artifacts(cat, model, before, oldbytes))
        c.validate_artifacts(cat, model, before, oldbytes, allow_missing_hashes=True)
        c.validate_artifacts(cat, model, after, newbytes)

    def test_v2_missing_target_or_other_artifact_is_not_sidecar_exception(self):
        sidecar = "stage/p/.lake/build/lib/lean/Single.olean.hash"
        for missing in (sidecar[:-5], "stage/p/.lake/build/ir/Single.setup.json",
                        "stage/p/.lake/build/lib/lean/Single.trace", "stage/p/.lake/build/ir/Single.c"):
            with self.subTest(missing=missing):
                cat, model, _, after, oldbytes, newbytes = self.missing_sidecars_fixture([sidecar])
                oldbytes.pop(missing)
                before = observed(oldbytes, after)
                self.rejects(lambda: self.transition((cat, model, before, after, oldbytes, newbytes), "freshness"))

    def test_v2_half_absent_sidecar_observations_are_rejected(self):
        sidecar = "stage/p/.lake/build/lib/lean/Single.olean.hash"
        cat, model, _, after, _, data = simple_fixture()
        for remove_node, remove_payload in ((True, False), (False, True)):
            with self.subTest(remove_node=remove_node, remove_payload=remove_payload):
                before, oldbytes = copy.deepcopy(after), dict(data)
                if remove_node:
                    before.pop(sidecar)
                if remove_payload:
                    oldbytes.pop(sidecar)
                self.rejects(lambda: self.transition((cat, model, before, after, oldbytes, data), "freshness"))

    def test_v2_final_sidecars_remain_complete_exact_and_regular(self):
        sidecar = "stage/p/.lake/build/lib/lean/Single.olean.hash"
        for replacement in (None, b"0000000000000000", b"6ccb214a796350f7\n"):
            with self.subTest(replacement=replacement):
                cat, model, before, _, oldbytes, newbytes = self.missing_sidecars_fixture([sidecar])
                if replacement is None:
                    newbytes.pop(sidecar)
                else:
                    newbytes[sidecar] = replacement
                after = observed(newbytes, before)
                self.rejects(lambda: self.transition((cat, model, before, after, oldbytes, newbytes), "freshness"))
        for field, value in (("kind", "symlink"), ("nlink", 2)):
            with self.subTest(field=field):
                fx = list(self.missing_sidecars_fixture([sidecar]))
                fx[3][sidecar][field] = value
                self.rejects(lambda: self.transition(fx, "freshness"))

    def test_v2_missing_hash_does_not_excuse_existing_corrupt_hash(self):
        missing = "stage/p/.lake/build/lib/lean/Single.olean.hash"
        corrupt = "stage/p/.lake/build/lib/lean/Single.ilean.hash"
        cat, model, _, after, oldbytes, newbytes = self.missing_sidecars_fixture([missing])
        oldbytes[corrupt] = b"0000000000000000"
        before = observed(oldbytes, after)
        self.rejects(lambda: self.transition((cat, model, before, after, oldbytes, newbytes), "freshness"))

    def test_v2_exception_cannot_authorize_unregistered_hash(self):
        missing = "stage/p/.lake/build/lib/lean/Single.olean.hash"
        cat, model, before, _, oldbytes, newbytes = self.missing_sidecars_fixture([missing])
        newbytes["stage/p/.lake/build/ir/Single.setup.json.hash"] = b"0000000000000000"
        after = observed(newbytes, before)
        self.rejects(lambda: self.transition((cat, model, before, after, oldbytes, newbytes), "freshness"))

    def test_v2_allow_missing_hashes_requires_primitive_boolean(self):
        cat, model, _, after, _, data = simple_fixture()
        for flag in (None, 0, 1, "true", []):
            with self.subTest(flag=flag):
                self.rejects(lambda: c.validate_artifacts(cat, model, after, data, allow_missing_hashes=flag))



if __name__ == "__main__":
    unittest.main()
