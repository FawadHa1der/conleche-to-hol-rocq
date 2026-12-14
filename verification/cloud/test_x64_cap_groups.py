"""Cross-check emitted Rocq literals against the staged program and checker ELF."""
import os
from pathlib import Path
import unittest

import generate_x64_cap_groups as gen
from inspect_x64_cap_body import layout, read_guards

ARTIFACT = Path(__file__).resolve().parents[2] / "con-agua-hol-light/artifact"
ELF = os.environ.get("X64_CHECKER_ELF")


class CapGroups(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        plan = layout(read_guards(ARTIFACT / "staged"))
        cls.image = plan.image
        cls.raw = cls.image[gen.START:gen.STOP]
        cls.report = {"groups": plan.rows, "slot_count": 181}

    def test_reproduce_both_files(self):
        self.assertEqual(gen.COMMITTED.read_bytes(), gen.render(self.raw, self.report))
        self.assertEqual(gen.COMMITTED_ELF.read_bytes(), gen.render_image(self.image))

    def test_reject_changed_group_bytes(self):
        for i, value in enumerate(self.raw):
            wrong = self.raw[:i] + bytes([value ^ 1]) + self.raw[i+1:]
            with self.assertRaises(ValueError, msg=f"accepted changed group byte {i}"):
                gen.render(wrong, self.report)

    def test_reject_changed_image_bytes(self):
        for i, value in enumerate(self.image):
            wrong = self.image[:i] + bytes([value ^ 1]) + self.image[i+1:]
            with self.assertRaises(ValueError, msg=f"accepted changed image byte {i}"):
                gen.render_image(wrong)

    def test_wrong_staged_order(self):
        rows = self.report["groups"].copy()
        rows[1], rows[2] = rows[2], rows[1]
        with self.assertRaisesRegex(ValueError, "ELF differs from source group"):
            gen.render(self.raw, dict(self.report, groups=rows))

    @unittest.skipUnless(ELF, "set X64_CHECKER_ELF to verify the real checker binary")
    def test_read_elf(self):
        report = gen.generate(Path(ELF), ARTIFACT / "checker.s")
        self.assertEqual(report["slot_steps"], 943)
        self.assertEqual(report["image_bytes"], 6615)
        self.assertFalse(report["proof_acceptance"])


if __name__ == "__main__":
    unittest.main()
