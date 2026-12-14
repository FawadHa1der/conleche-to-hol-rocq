"""Local dispatcher checks. Set X64_CHECKER_ELF to also verify the pinned binary."""
import os
import re
from pathlib import Path
import unittest

from inspect_x64_check_mode import (
    CHECK, CHECK_A, FIRST_LINE, FUNCTION_SHA, LAYOUT, SYMBOLS, check, check_relocation,
    mode3_path, sha, verify_function,
)

ASSEMBLY = Path(__file__).resolve().parents[2] / "con-agua-hol-light/artifact/checker.s"
ELF = os.environ.get("X64_CHECKER_ELF")
IMAGE = bytes.fromhex(
    "4889e0492b47084883f8100f8295c4feff4883ec084983bfe0a70000017519"
    "48c7c7010000004983ee010f8276c4feff4883c408eb55eb00"
    "4983bfe0a7000003751948c7c7000000004983ee010f8253c4feff4883c408eb32"
    "eb004983bfe0a700000275154983ee010f8237c4feff4883c408e90a080000"
    "eb00e930c4feff48c7c0000000004883c408c3"
)


class CheckModeInspection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lines = ASSEMBLY.read_text(encoding="ascii").splitlines()
        cls.lines = lines[FIRST_LINE - 1:FIRST_LINE - 1 + len(LAYOUT)]

    def test_exact_mode3_path(self):
        self.assertEqual(sha(IMAGE), FUNCTION_SHA)
        rows, labels = verify_function(IMAGE, self.lines, SYMBOLS)
        self.assertEqual(len(rows), 32)
        self.assertEqual(labels[".Lca_check_1E"], CHECK + 56)
        self.assertEqual(labels[".Lca_check_21E"], CHECK + 91)
        path = mode3_path(rows)
        self.assertEqual(len(path), 14)
        self.assertEqual(b"".join(bytes.fromhex(r["bytes_hex"]) for r in path),
                         IMAGE[:31] + IMAGE[56:89])
        self.assertEqual(path[-1]["path_successor_va"], CHECK_A)
        self.assertEqual([(r["image_offset"], r["taken"], r["displacement"],
                           r["target_virtual_address"]) for r in path if "taken" in r],
                         [(11, False, -80747, 0x1AE8D2), (29, True, 25, 0x1C2464),
                          (64, False, 25, 0x1C2487), (77, False, -80813, 0x1AE8D2),
                          (87, True, 50, 0x1C24B7)])

    def test_rocq_literal_ranges(self):
        # Reuse the independently fixed ELF image from this test, including
        # its skipped blocks. Do not infer branch targets from the literals.
        src = (ASSEMBLY.parents[2] / "rocq/X64CheckModeBytes.v").read_text()
        for name, begin, end in [("checkHeadBytes", 0, 31), ("checkThreeBytes", 56, 89)]:
            matches = re.findall(
                rf"^Definition {name} : list Z := \[([0-9;\s]+)\]\.$", src, re.M)
            self.assertEqual(len(matches), 1)
            self.assertEqual(bytes(map(int, matches[0].split(";"))), IMAGE[begin:end])
        self.assertIn("Definition checkAPC b := W (b + 1844407).", src.splitlines())
        self.assertEqual(CHECK_A, 1844407)
        self.assertEqual(CHECK, 1844268)
        self.assertIn("  BytesAt m (checkPC b) (map B checkHeadBytes) /\\", src.splitlines())
        self.assertIn("  BytesAt m (checkModePC b 56) (map B checkThreeBytes).", src.splitlines())

    def test_reject_every_altered_byte_including_skipped_blocks(self):
        for i in range(len(IMAGE)):
            edited = bytearray(IMAGE)
            edited[i] ^= 0x80
            with self.subTest(offset=i), self.assertRaises(ValueError):
                verify_function(edited, self.lines, SYMBOLS)
        for edited in (IMAGE[:89], IMAGE[:-1], IMAGE + b"\x00"):
            with self.assertRaises(ValueError):
                verify_function(edited, self.lines, SYMBOLS)

    def test_reject_changed_source_or_symbol(self):
        for i in range(len(self.lines)):
            edited = self.lines.copy()
            edited[i] = "nop"
            with self.subTest(line=FIRST_LINE + i), self.assertRaises(ValueError):
                verify_function(IMAGE, edited, SYMBOLS)
        for name in SYMBOLS:
            moved = dict(SYMBOLS)
            moved[name] += 1
            with self.subTest(symbol=name), self.assertRaises(ValueError):
                verify_function(IMAGE, self.lines, moved)

    def test_relocation_width(self):
        for pos in (CHECK - 8, CHECK_A):
            check_relocation(pos)
        for pos in (CHECK - 7, CHECK, CHECK + 56, CHECK + 89, CHECK_A - 1):
            with self.subTest(address=pos), self.assertRaises(ValueError):
                check_relocation(pos)

    @unittest.skipUnless(ELF, "set X64_CHECKER_ELF to verify the pinned ELF")
    def test_pinned_elf_and_assembly(self):
        result = check(Path(ELF), ASSEMBLY)
        self.assertEqual(result["image_file_offset"], 0x1C142C)
        self.assertEqual(result["image_hex"], IMAGE.hex())
        self.assertEqual(result["dynamic_relocations_inspected"], 35)
        self.assertEqual(result["dynamic_relocations_in_image"], 0)
        self.assertEqual([s["size"] for s in result["mode3_slices"]], [31, 33])
        self.assertEqual([s["sha256"] for s in result["mode3_slices"]], [
            "30ebd4c880d6e59f68255ba4d79659fcc3e834b3f39a84ccc1c6c57756b85a24",
            "3f077aab4df39412783e70c1936dac7cfa98d064b85541dc8f3bfbd13681be6c",
        ])
        self.assertFalse(result["proof_acceptance"])
        self.assertFalse(result["full_port_complete"])


if __name__ == "__main__":
    unittest.main()
