"""Run with python3 -B -m unittest discover -s verification/cloud -p test_hol_log_cold.py.

All builds, commits, and deliberately damaged evidence are temporary fixtures.
The real repository, proof mounts and allowlist are never targets.
"""
import io
import os
from pathlib import Path
import stat
import subprocess
import tarfile
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import hol_log_cold as cold


FIRST = "hol-linux-knot-65-110-v7"
SECOND = "hol-rows-111-166-v3"
LEGACY = "hol-linux-knot-111-166-v2"
ATTEMPT = "20261216T205957-" + "d" * 32
RAW = b"Ocaml\n\x00\xff" * 155000
ORIGINAL = (0o640, 1600000000000000001, 1700000000000000039)


class FailedLogs(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.repo = self.root / "repo"
        self.repo.mkdir()
        self.native = self.root / "native"
        self.manifest = self.root / "plan.json"
        self.git("init", "-q")
        mocked = patch.dict(cold.PINS, {}, clear=True)
        mocked.start()
        self.addCleanup(mocked.stop)
        for name in (FIRST, SECOND, LEGACY):
            self.build(name)
        self.git("add", "verification")
        self.git("commit", "-qm", "fixture")
        self.plan()

    def git(self, *args):
        subprocess.run(["git", "-c", "user.name=Fixture", "-c", "user.email=test@example.org",
                        "-c", "commit.gpgsign=false", *args],
                       check=True, cwd=self.repo, env={"PATH": "/usr/bin:/bin"})

    def log(self, name):
        return self.native / name / "evidence" / ATTEMPT / cold.LOG

    def archive(self, name):
        return self.repo / cold.EVIDENCE / name / "build.tar.gz"

    def build(self, name, *, corrupt_member=False, duplicate=False, unsafe=False):
        build = self.native / name
        log = self.log(name)
        log.parent.mkdir(exist_ok=True, parents=True)
        log.write_bytes(RAW)
        os.chmod(log, ORIGINAL[0])
        bounds = dict(first=65, last=110) if name == FIRST else dict(first=111, last=166)
        command = dict(cwd=str(build), status="command_failed", command=["ocamlrun"])
        common = dict(exit_code=-15 if name == FIRST else 2, **cold.INCOMPLETE)
        receipt = cold.canonical(dict(**command, **common,
                                      evidence_files={cold.LOG: cold.digest(RAW)}))
        receipt_sha = cold.digest(receipt)
        (log.parent / "receipt.json").write_bytes(receipt)
        last = dict(label="ocamlrun", attempt=str(log.parent), receipt_sha256=receipt_sha,
                    **command)
        result = dict(status="incomplete", **cold.INCOMPLETE, **bounds, commands=[last])
        (build / "knot-result.json").write_bytes(cold.canonical(result))
        archive = self.archive(name)
        archive.parent.mkdir(parents=True, exist_ok=True)
        review = dict(status="command_failed", **common)
        if name == LEGACY:
            review.update(commands=1, failed="ocamlrun", receipt_sha256=receipt_sha)
        else:
            review.update(**bounds, command_receipts_verified=1,
                          last_receipt_sha256=receipt_sha, log_sha256=cold.digest(RAW))
        review_file = "failed-review.json" if name == FIRST else "diagnosis.json"
        (archive.parent / review_file).write_bytes(cold.canonical(review))
        with tarfile.open(archive, "w:gz") as tar:
            prefix = {FIRST: name, SECOND: ".", LEGACY: ".proof-native/" + name}[name]
            for path in (log, log.parent / "receipt.json", build / "knot-result.json"):
                member = tarfile.TarInfo(prefix + "/" + str(path.relative_to(build)))
                data = b"changed" if corrupt_member and path == log else path.read_bytes()
                member.size = len(data)
                tar.addfile(member, io.BytesIO(data))
                if duplicate and path == log:
                    tar.addfile(member, io.BytesIO(data))
            if unsafe:
                member = tarfile.TarInfo("../command.log")
                tar.addfile(member)
        sha = cold.digest(archive.read_bytes())
        sidecar = archive.parent / "build.tar.gz.sha256"
        sidecar.write_text(f"{sha}  {archive.relative_to(self.repo)}\n")
        cold.PINS[name] = cold.Pin(sha, receipt_sha, cold.digest(RAW))
        os.utime(log, ns=ORIGINAL[1:])

    def plan(self, *names):
        data = cold.execute(self.repo, self.native, "plan", names=names)
        self.manifest.write_bytes(cold.canonical(data))
        self.sha = cold.digest(self.manifest.read_bytes())

    def run_op(self, op, apply=True):
        return cold.execute(self.repo, self.native, op, manifest=self.manifest,
                            sha256=self.sha, apply=apply)

    def test_dry_run_roundtrip_and_idempotence(self):
        self.assertEqual(self.run_op("retire", False)["change_bytes"], 3 * len(RAW))
        self.assertTrue(self.log(FIRST).exists())
        self.assertEqual(self.run_op("retire")["change_bytes"], 3 * len(RAW))
        self.assertEqual(self.run_op("retire")["change_bytes"], 0)
        self.assertEqual(self.run_op("restore", False)["change_bytes"], 3 * len(RAW))
        self.assertFalse(self.log(FIRST).exists())
        self.run_op("verify", False)
        self.assertEqual(self.run_op("restore")["change_bytes"], 3 * len(RAW))
        self.assertEqual(self.run_op("restore")["change_bytes"], 0)
        for name in cold.PINS:
            log = self.log(name)
            s = log.stat()
            self.assertEqual((stat.S_IMODE(s.st_mode), s.st_atime_ns, s.st_mtime_ns), ORIGINAL)
            self.assertEqual(log.read_bytes(), RAW)
            self.assertEqual(s.st_nlink, 1)
        self.assertFalse(self.run_op("verify", False)["proof_acceptance"])

    def test_selected_subset(self):
        self.plan(SECOND)
        self.run_op("retire")
        self.assertFalse(self.log(SECOND).exists())
        self.assertTrue(self.log(FIRST).exists())
        with self.assertRaises(ValueError):
            self.plan("hol-linux-knot-65-110-v9")
        with self.assertRaises(ValueError):
            self.plan(SECOND, SECOND)

    def test_retry_after_interrupted_retire_and_restore(self):
        unlink = os.unlink
        count = 0

        def interrupted(*args, **kw):
            nonlocal count
            count += 1
            if count == 2:
                raise InterruptedError
            return unlink(*args, **kw)

        with patch.object(cold.os, "unlink", interrupted), self.assertRaises(InterruptedError):
            self.run_op("retire")
        self.assertEqual(self.run_op("retire")["change_bytes"], 2 * len(RAW))
        with patch.object(cold.os, "link", side_effect=InterruptedError), \
                self.assertRaises(InterruptedError):
            self.run_op("restore")
        self.assertFalse(self.log(FIRST).exists())
        self.assertEqual(self.run_op("restore")["change_bytes"], 3 * len(RAW))

    def test_mutations_abort_before_first_retirement(self):
        last = self.log(LEGACY)
        archive = self.archive(LEGACY)
        paths = [self.manifest, last, last.parent / "receipt.json",
                 self.native / LEGACY / "knot-result.json", archive,
                 archive.parent / "build.tar.gz.sha256", archive.parent / "diagnosis.json"]
        for path in paths:
            with self.subTest(path=path):
                old = path.read_bytes()
                path.write_bytes(old[:-1] + bytes([old[-1] ^ 1]))
                with self.assertRaises(ValueError):
                    self.run_op("retire")
                self.assertTrue(self.log(FIRST).exists())
                path.write_bytes(old)
                if path == last:
                    os.utime(last, ns=ORIGINAL[1:])
        os.chmod(last, 0o600)
        with self.assertRaises(ValueError):
            self.run_op("retire")
        self.assertTrue(self.log(FIRST).exists())

    def test_missing_git_blob_even_if_all_local_bytes_match(self):
        rel = self.archive(SECOND).relative_to(self.repo)
        self.git("rm", "-q", "--cached", str(rel))
        self.git("commit", "-qm", "drop archived blob from HEAD")
        with self.assertRaises(ValueError):
            self.run_op("retire")
        self.assertTrue(self.log(FIRST).exists())

    def test_committed_archive_member_integrity(self):
        for flag in ("corrupt_member", "duplicate", "unsafe"):
            with self.subTest(flag=flag):
                self.build(LEGACY, **{flag: True})
                self.git("add", "verification")
                self.git("commit", "-qm", flag)
                with self.assertRaises(ValueError):
                    self.plan(LEGACY)
                self.assertTrue(self.log(LEGACY).exists())

    def test_linked_files_and_directories(self):
        log = self.log(SECOND)
        alt = self.root / "copy"
        os.link(log, alt)
        with self.assertRaises(ValueError):
            self.run_op("retire")
        log.unlink()
        log.symlink_to(alt)
        with self.assertRaises(OSError):
            self.run_op("retire")
        log.unlink()
        alt.rename(log)
        log.parent.rename(alt)
        log.parent.symlink_to(alt, target_is_directory=True)
        with self.assertRaises(OSError):
            self.run_op("retire")
        self.assertTrue(self.log(FIRST).exists())

    def test_restore_never_clobbers(self):
        self.run_op("retire")
        last = self.log(LEGACY)
        last.write_bytes(b"foreign bytes")
        with self.assertRaises(ValueError):
            self.run_op("restore")
        self.assertEqual(last.read_bytes(), b"foreign bytes")
        self.assertFalse(self.log(FIRST).exists())
        last.unlink()
        link = os.link

        def race(src, dst, **kwargs):
            self.log(FIRST).write_bytes(b"racing writer")
            link(src, dst, **kwargs)

        with patch.object(cold.os, "link", race), self.assertRaises(FileExistsError):
            self.run_op("restore")
        self.assertEqual(self.log(FIRST).read_bytes(), b"racing writer")

    def test_wrong_manifest_pin_and_missing_receipt(self):
        self.sha = "0" * 64
        with self.assertRaises(ValueError):
            self.run_op("retire")
        self.plan()
        (self.log(LEGACY).parent / "receipt.json").unlink()
        with self.assertRaises(FileNotFoundError):
            self.run_op("retire")
        self.assertTrue(self.log(FIRST).exists())


if __name__ == "__main__":
    unittest.main()
