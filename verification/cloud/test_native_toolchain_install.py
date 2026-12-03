#!/usr/bin/env python3
"""Negative integrity cases for the archived-distribution resume verifier."""
import importlib.util
import io
from pathlib import Path
import subprocess
import tarfile
import tempfile
import unittest

SPEC = importlib.util.spec_from_file_location("native_install", Path(__file__).with_name("install-native-tools.py"))
INSTALL = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(INSTALL)


class ExtractionIntegrity(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        archive = self.root / "test.tar"
        with tarfile.open(archive, "w") as tar:
            directory = tarfile.TarInfo("test")
            directory.type, directory.mode = tarfile.DIRTYPE, 0o755
            tar.addfile(directory)
            member = tarfile.TarInfo("test/tool")
            member.size, member.mode = 4, 0o700
            tar.addfile(member, io.BytesIO(b"test"))
        self.archive = self.root / "test.tar.zst"
        subprocess.run(["zstd", "-q", str(archive), "-o", str(self.archive)], check=True)
        self.parent = self.root / "extracted"
        (self.parent / "test").mkdir(parents=True)
        self.file = self.parent / "test/tool"
        self.file.write_bytes(b"test")
        self.file.chmod(0o700)

    def verify(self):
        return INSTALL.verify_extraction(self.archive, self.parent, "test")

    def test_valid(self):
        self.assertIn("test/tool", self.verify())

    def test_corrupt_bytes(self):
        self.file.write_bytes(b"bad!")
        with self.assertRaisesRegex(RuntimeError, "bytes differ"):
            self.verify()

    def test_extra_file(self):
        (self.parent / "test/extra").write_bytes(b"untrusted")
        with self.assertRaisesRegex(RuntimeError, "Unexpected or missing paths"):
            self.verify()

    def test_substituted_symlink(self):
        self.file.unlink()
        self.file.symlink_to("/etc/hostname")
        with self.assertRaisesRegex(RuntimeError, "Missing/different archive file"):
            self.verify()


if __name__ == "__main__":
    unittest.main()
