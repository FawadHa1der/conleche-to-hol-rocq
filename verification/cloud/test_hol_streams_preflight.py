#!/usr/bin/env python3
"""Installed-package metadata fixtures; no compiler or HOL is executed."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from bootstrap_hol import streams_metadata_paths, verify_streams_install


class StreamsPreflightTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.prefix = self.root / "prefix"
        self.package = self.prefix / "lib/camlp-streams"
        self.package.mkdir(parents=True)
        for name in ("META", "camlp_streams.cma", "genlex.cmi", "stream.cmi", "opam"):
            (self.package / name).write_text("synthetic fixture; never executed")
        self.metadata = streams_metadata_paths(self.prefix)
        for p in self.metadata:
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text("synthetic fixture")
        self.metadata[0].write_text('roots: ["camlp-streams.5.0.1"]\ninstalled: [\n "camlp-streams.5.0.1"\n]\n')

    def check(self, raw="[unspecified]"):
        return verify_streams_install(self.prefix, self.package, raw)

    def test_unspecified_findlib_preserved_with_installed_version(self):
        result = self.check()
        self.assertEqual(result["findlib_reported_version"], "[unspecified]")
        self.assertEqual(result["installed_opam_package"], "camlp-streams.5.0.1")
        self.assertEqual(len(result["metadata_sha256"]), 4)
        self.assertEqual(len(result["artifact_sha256"]), 5)

    def test_explicit_findlib_version_and_conflicting_version(self):
        self.assertEqual(self.check("5.0.1")["findlib_reported_version"], "5.0.1")
        for version in ("5.0.0", "", "unknown"):
            with self.subTest(version=version), self.assertRaises(ValueError):
                self.check(version)

    def test_root_claim_is_not_installed_state(self):
        self.metadata[0].write_text('roots: ["camlp-streams.5.0.1"]\ninstalled: ["other.1"]\n')
        with self.assertRaises(ValueError):
            self.check()

    def test_wrong_duplicate_or_malformed_installed_packages(self):
        for state in ('installed: ["camlp-streams.5.0.0"]',
                      'installed: ["camlp-streams.5.0.1" "camlp-streams.5.0.1"]',
                      'installed: ["camlp-streams.5.0.1"]\ninstalled: ["camlp-streams.5.0.1"]',
                      'installed: ["camlp-streams.5.0.1"]\ninstalled: "camlp-streams.5.0.0"',
                      'installed: ["camlp-streams.5.0.1"]\n  installed : "camlp-streams.5.0.0"',
                      'installed: ["camlp-streams.5.0.1" unexpected]',
                      'installed: ["camlp-streams.5.0.1"'):
            self.metadata[0].write_text(state)
            with self.subTest(state=state), self.assertRaises(ValueError):
                self.check()

    def test_missing_metadata_or_required_artifact(self):
        self.metadata[-1].unlink()
        with self.assertRaises(FileNotFoundError):
            self.check()
        self.metadata[-1].write_text("fixture")
        (self.package / "stream.cmi").unlink()
        with self.assertRaises(ValueError):
            self.check()

    def test_external_package_and_artifact_symlinks_rejected(self):
        external = self.root / "outside"
        external.mkdir()
        with self.assertRaises(ValueError):
            verify_streams_install(self.prefix, external, "[unspecified]")
        (external / "secret").write_text("fixture")
        (self.package / "extra").symlink_to(external / "secret")
        with self.assertRaises(ValueError):
            self.check()

    def test_metadata_symlink_escape_rejected(self):
        self.metadata[-1].unlink()
        outside = self.root / "metadata"
        outside.write_text("fixture")
        self.metadata[-1].symlink_to(outside)
        with self.assertRaises(ValueError):
            self.check()

    def test_changed_artifact_changes_recorded_inventory(self):
        first = self.check()
        (self.package / "stream.cmi").write_text("changed fixture")
        self.assertNotEqual(first["artifact_sha256"], self.check()["artifact_sha256"])


if __name__ == "__main__":
    unittest.main()
