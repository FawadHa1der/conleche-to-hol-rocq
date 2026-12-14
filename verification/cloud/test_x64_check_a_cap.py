"""Check the ca_f_check_a prologue, its signed transfers and Rocq literals."""
from pathlib import Path
import re
import unittest

from inspect_x64_check_a_cap import (
    CAP, CHECK_A, FIRST_LINE, IMAGE_SHA, OPS, RETURN, SYMBOLS, check, check_relocation,
    sha, verify,
)
from test_x64_check_mode import ASSEMBLY, ELF

IMAGE = bytes.fromhex(
    "4889e0492b4708483d800000000f8208c4feff4883ec3848893c244983ee010f82f6c3feffe89eb6ffff"
)


class CheckACapInspection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lines = ASSEMBLY.read_text(encoding="ascii").splitlines()
        cls.lines = lines[FIRST_LINE-1:FIRST_LINE + len(OPS) + 1]

    def test_signed_rel32(self):
        self.assertEqual(sha(IMAGE), IMAGE_SHA)
        rows = verify(IMAGE, self.lines, SYMBOLS)
        self.assertEqual([r["image_offset"] for r in rows], [0, 3, 7, 13, 19, 23, 27, 31, 37])
        self.assertEqual([(r["displacement"], r["target_virtual_address"])
                          for r in rows if "displacement" in r],
                         [(-80888, 0x1AE8D2), (-80906, 0x1AE8D2), (-18786, 0x1BDB7F)])
        self.assertEqual(RETURN, 1844449)
        self.assertEqual(CAP, 1825663)

    def test_reject_mutations(self):
        for i in range(len(IMAGE)):
            bad = bytearray(IMAGE)
            bad[i] ^= 1
            with self.subTest(index=i), self.assertRaises(ValueError):
                verify(bad, self.lines, SYMBOLS)
        for i in range(len(self.lines)):
            changed = self.lines.copy()
            changed[i] += "x"
            with self.subTest(line=i), self.assertRaises(ValueError):
                verify(IMAGE, changed, SYMBOLS)
        for name in SYMBOLS:
            moved = dict(SYMBOLS)
            moved[name] += 1
            with self.subTest(symbol=name), self.assertRaises(ValueError):
                verify(IMAGE, self.lines, moved)

    def test_overlap(self):
        for address in [CHECK_A - 8, RETURN]:
            check_relocation(address)
        for address in range(CHECK_A - 7, RETURN):
            with self.subTest(address=address), self.assertRaises(ValueError):
                check_relocation(address)

    def test_rocq_image(self):
        src = (ASSEMBLY.parents[2] / "rocq/X64CheckACapBytes.v").read_text()
        matches = re.findall(r"^Definition checkACapBytes : list Z :=\s*\[([0-9;\s]+)\]\.", src, re.M)
        self.assertEqual(len(matches), 1)
        self.assertEqual(bytes(map(int, matches[0].split(";"))), IMAGE)
        self.assertIn("BytesAt m (checkAPC b) (map B checkACapBytes)", src)
        self.assertIn("capPC b := W (b + 1825663)", src)

    @unittest.skipUnless(ELF, "set X64_CHECKER_ELF to verify the pinned ELF")
    def test_elf(self):
        result = check(Path(ELF), ASSEMBLY)
        self.assertEqual(result["image_hex"], IMAGE.hex())
        self.assertEqual(result["dynamic_relocations_inspected"], 35)
        self.assertEqual(result["dynamic_relocations_in_image"], 0)
        self.assertEqual(result["return_address"], CHECK_A + len(IMAGE))
        self.assertFalse(result["proof_acceptance"])
        self.assertFalse(result["full_port_complete"])


if __name__ == "__main__":
    unittest.main()
