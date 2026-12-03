#!/usr/bin/env python3
"""Synthetic negative checks: optimized Python must reject untrusted archives."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


HELPER = Path(__file__).with_name('cache-linux-dependencies.py')


class DependencyIntegrityTests(unittest.TestCase):
    def run_invalid_metadata(self, checksum):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'cloud-bootstrap').mkdir()
            metadata = root / 'opam-repository/packages/fmt/fmt.0.11.0/opam'
            metadata.parent.mkdir(parents=True)
            metadata.write_text(f'url {{ {checksum} }}\n')
            shim = root / 'bin'
            shim.mkdir()
            curl = shim / 'curl'
            curl.write_text('#!/bin/sh\nfor argument do last="$argument"; done\n'
                            'printf "synthetic corrupted download" > "$last"\n')
            curl.chmod(0o755)
            environment = os.environ.copy()
            environment['PYTHONOPTIMIZE'] = '1'
            environment['PATH'] = str(shim) + os.pathsep + environment['PATH']
            result = subprocess.run([sys.executable, str(HELPER), '--proof-root', str(root)],
                                    env=environment, capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertFalse((root / 'opam/download-cache').exists())
            return result.stderr

    def test_missing_checksum_rejected_when_optimized(self):
        self.assertIn('No trusted checksums', self.run_invalid_metadata(''))

    def test_corrupted_download_rejected_when_optimized(self):
        checksum = 'checksum: "sha256=' + '0' * 64 + '"'
        self.assertIn('Mirror mismatch', self.run_invalid_metadata(checksum))


if __name__ == '__main__':
    unittest.main()
