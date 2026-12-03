#!/usr/bin/env python3
"""Independent native-tool integrity regressions; no compiler/build execution."""
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import tarfile
import tempfile
import unittest


def load(name, filename):
    spec = importlib.util.spec_from_file_location(name, Path(__file__).with_name(filename))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


INSTALL = load("review_native_install", "install-native-tools.py")
VALIDATE = load("review_native_validate", "validate-native-tools.py")


class NativeIntegrityReview(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="native-review-")
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.parent = self.root / "extracted"
        self.top = self.parent / "dist"
        self.top.mkdir(parents=True)

    def archive(self, rows):
        archive = self.root / "fixture.tar"
        with tarfile.open(archive, "w") as stream:
            for name, kind, value in rows:
                member = tarfile.TarInfo(name)
                member.mode = 0o700
                if kind == "directory":
                    member.type = tarfile.DIRTYPE
                    stream.addfile(member)
                elif kind == "symlink":
                    member.type = tarfile.SYMTYPE
                    member.linkname = value
                    stream.addfile(member)
                else:
                    member.size = len(value)
                    stream.addfile(member, io.BytesIO(value))
        compressed = self.root / "fixture.tar.zst"
        subprocess.run(["zstd", "-q", "-f", str(archive), "-o", str(compressed)], check=True)
        return compressed

    def clean(self):
        tool = self.top / "tool"
        tool.write_bytes(b"fixture")
        tool.chmod(0o700)
        return self.archive([("dist", "directory", None), ("dist/tool", "file", b"fixture")])

    def test_repeat_verification_preserves_bytes(self):
        archive = self.clean()
        before = (self.top / "tool").read_bytes()
        first = INSTALL.verify_extraction(archive, self.parent, "dist")
        self.assertEqual(first, INSTALL.verify_extraction(archive, self.parent, "dist"))
        self.assertEqual((self.top / "tool").read_bytes(), before)

    def test_extra_empty_directory_rejected(self):
        archive = self.clean()
        (self.top / "extra").mkdir()
        with self.assertRaisesRegex(RuntimeError, "Unexpected or missing paths"):
            INSTALL.verify_extraction(archive, self.parent, "dist")

    def test_symlink_parent_rejected_without_archive_directory_entry(self):
        outside = self.root / "outside"
        outside.mkdir()
        (outside / "tool").write_bytes(b"fixture")
        (outside / "tool").chmod(0o700)
        (self.top / "nested").symlink_to(outside, target_is_directory=True)
        archive = self.archive([("dist", "directory", None), ("dist/nested/tool", "file", b"fixture")])
        with self.assertRaisesRegex(RuntimeError, "Symlinked archive-member parent"):
            INSTALL.verify_extraction(archive, self.parent, "dist")

    def test_duplicate_member_rejected(self):
        self.clean()
        archive = self.archive([("dist", "directory", None), ("dist/tool", "file", b"fixture"),
                                ("dist/tool", "file", b"fixture")])
        with self.assertRaisesRegex(RuntimeError, "Duplicate archive member"):
            INSTALL.verify_extraction(archive, self.parent, "dist")

    def test_escaping_archive_member_rejected(self):
        archive = self.archive([("dist", "directory", None), ("dist/../outside", "file", b"fixture")])
        with self.assertRaisesRegex(RuntimeError, "Unsafe or unexpected archive member"):
            INSTALL.verify_extraction(archive, self.parent, "dist")

    def test_escaping_archive_symlink_rejected(self):
        outside = self.root / "outside"
        outside.write_bytes(b"fixture")
        (self.top / "link").symlink_to(outside)
        archive = self.archive([("dist", "directory", None), ("dist/link", "symlink", str(outside))])
        with self.assertRaises(ValueError):
            INSTALL.verify_extraction(archive, self.parent, "dist")

    def test_symlinked_destination_parent_and_leaf_rejected(self):
        outside = self.root / "outside"
        outside.mkdir()
        link = self.root / "redirect"
        link.symlink_to(outside, target_is_directory=True)
        for path in (link, link / "new-file"):
            with self.subTest(path=path), self.assertRaises(RuntimeError):
                INSTALL.safe_destination(path)

    def test_non_directory_destination_parent_rejected(self):
        plain = self.root / "plain"
        plain.write_text("preserved")
        with self.assertRaises(RuntimeError):
            INSTALL.safe_destination(plain / "new-file")
        self.assertEqual(plain.read_text(), "preserved")

    def test_empty_distribution_receipt_rejected(self):
        root = self.root / "native-tools"
        (root / "lean").mkdir(parents=True)
        (root / "bin").mkdir()
        wrapper = root / "bin/cc"
        wrapper.write_text("synthetic; never executed")
        receipt = self.root / "receipt.json"
        receipt.write_text(json.dumps({"status": "installed; compilation/project validation still required",
                                      "distributions": {}, "cc_wrapper_sha256": VALIDATE.sha(wrapper)}))
        with self.assertRaises(RuntimeError):
            VALIDATE.verify_installation(root, receipt, VALIDATE.sha(receipt))


if __name__ == "__main__":
    unittest.main()
