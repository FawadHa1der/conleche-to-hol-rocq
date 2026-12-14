"""Finite checks for the four instructions after presize_tables."""
from pathlib import Path
import re
import unittest

from inspect_x64_intern_call import (
    FIRST_LINE, LAST_LINE, RETURN, RETURN_CODE, ROCQ, START, SYMBOLS, check, check_relocation,
    check_rocq, staged_context, verify,
)
from test_x64_check_mode import ASSEMBLY, ELF

IMAGE = bytes.fromhex("48894424104983ee010f8231c3feffe822480400")


class InternCallInspection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lines = ASSEMBLY.read_text(encoding="ascii").splitlines()[FIRST_LINE-1:LAST_LINE+1]

    def test_context(self):
        staged = ASSEMBLY.parent / "staged"
        raw, inline = [(staged / name).read_bytes() for name in ("checker.prog", "checker-inlined.prog")]
        self.assertEqual(staged_context(raw, False), staged_context(inline, True))
        for old in (b"call (2) intern_reserved_pins ()", b"call (2) builtin_prelude ()",
                    b"fn intern_reserved_pins 0 5"):
            with self.subTest(old=old), self.assertRaises(ValueError):
                staged_context(inline.replace(old, b"skip"), True)

    def test_edges(self):
        rows = verify(IMAGE, self.lines, SYMBOLS)
        self.assertEqual([row["image_offset"] for row in rows], [0, 5, 9, 15])
        self.assertEqual([(r["displacement"], r["target_virtual_address"]) for r in rows[2:]],
                         [(-81103, 0x1AE8D2), (280610, 0x206DC8)])
        self.assertEqual(START + rows[-1]["next_image_offset"], RETURN)

    def test_rocq(self):
        source = ROCQ.read_text()
        check_rocq(source, IMAGE)
        self.assertIn("BytesAt m (afterPresizeCall b) (map B internCallBytes)", source)
        self.assertIn(f"Definition afterInternCall b := internOffset b {RETURN - START}.", source)
        bounds = re.findall(r"^Lemma intern_op_\d+ b : InternEncoding b (\d+) (\d+) ", source, re.M)
        rows = verify(IMAGE, self.lines, SYMBOLS)
        self.assertEqual([(int(i), int(n)) for i, n in bounds],
                         [(r["image_offset"], r["next_image_offset"] - r["image_offset"]) for r in rows])
        with self.assertRaisesRegex(ValueError, "internCallBytes"):
            check_rocq(source, IMAGE[:-1])

    def test_mutations(self):
        for wrong in (IMAGE[:-1], IMAGE + RETURN_CODE):
            with self.assertRaises(ValueError):
                verify(wrong, self.lines, SYMBOLS)
        for i in range(len(IMAGE)):
            altered = bytearray(IMAGE)
            altered[i] ^= 1
            with self.subTest(index=i), self.assertRaises(ValueError):
                verify(altered, self.lines, SYMBOLS)
        for i in range(len(self.lines)):
            wrong = self.lines.copy()
            wrong[i] += "x"
            with self.subTest(line=i), self.assertRaises(ValueError):
                verify(IMAGE, wrong, SYMBOLS)
        for name, value in SYMBOLS.items():
            with self.subTest(symbol=name), self.assertRaises(ValueError):
                verify(IMAGE, self.lines, {**SYMBOLS, name: value + 1})

    def test_relocations(self):
        check_relocation(START - 8)
        check_relocation(RETURN + len(RETURN_CODE))
        for pos in range(START - 7, RETURN + len(RETURN_CODE)):
            with self.subTest(address=pos), self.assertRaises(ValueError):
                check_relocation(pos)

    @unittest.skipUnless(ELF, "set X64_CHECKER_ELF to verify the pinned ELF")
    def test_elf(self):
        report = check(Path(ELF), ASSEMBLY)
        self.assertEqual(report["image_hex"], IMAGE.hex())
        self.assertEqual(report["return_address"], 0x1C25A6)
        self.assertEqual(report["dynamic_relocations_inspected"], 35)
        self.assertFalse(report["proof_acceptance"])
        self.assertFalse(report["full_port_complete"])
