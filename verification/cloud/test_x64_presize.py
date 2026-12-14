"""Finite checks for ca_f_presize_tables. X64_CHECKER_ELF enables the pinned ELF test."""
import json
from pathlib import Path
import re
import unittest

from generate_x64_presize_ops import COMMITTED, check_literal, render
from inspect_x64_presize import (
    END, END_LINE, FIRST_LINE, IMAGE_SHA, PREFIX_SHA, PREFIX_SIZE, PREFIX_STEPS,
    RETURN, RETURN_CODE, SHIFTS, START, STORES, SYMBOLS, TAIL, check, check_relocation,
    declarations, descriptors, layout, read_staged, setup, sha, verify,
)
from test_x64_check_mode import ASSEMBLY, ELF

STAGED = ASSEMBLY.parent / "staged"


class PresizeInspection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.length, cls.groups = read_staged(STAGED)
        cls.plan = layout(cls.length, cls.groups)
        cls.source = ASSEMBLY.read_text(encoding="ascii").splitlines()
        cls.lines = cls.source[FIRST_LINE-1:END_LINE]

    def test_staged_operands(self):
        self.assertEqual(self.length, 1480)
        self.assertEqual([(g.array, g.shift, g.base, g.length) for g in self.groups],
                         [(5, 6, 96, 1560), (28, 9, 456, 1920), (30, 10, 488, 1952)])
        table = json.loads((STAGED / "checker-table.json").read_bytes())
        table["arrAt"][10][0] = 6
        with self.assertRaises(ValueError):
            descriptors(table)
        for name, inline, old, new in [
            ("checker", False, "app_presize ((v 0))", "lam_presize ((v 0))"),
            ("checker", False, "(b shr (v 1) (c 32))", "(b shr (v 1) (c 31))"),
            ("checker-inlined", True, "(n8 243) (c 6)", "(n8 244) (c 6)"),
            ("checker-inlined", True, "(n64t 28 (c 0))", "(n64t 28 (c 1))"),
            ("checker-inlined", True, "(s64t 30 (c 0)", "(s64t 29 (c 0)"),
        ]:
            raw = (STAGED / f"{name}.prog").read_bytes()
            with self.subTest(old=old), self.assertRaises(ValueError):
                declarations(raw.replace(old.encode(), new.encode()), inline)

    def test_control_flow(self):
        plan = self.plan
        branches = verify(plan.image, self.lines, SYMBOLS, plan)
        self.assertEqual((len(plan.image), len(plan.rows), sha(plan.image)), (804, 186, IMAGE_SHA))
        self.assertEqual([(r["image_offset"], r["displacement"]) for r in branches], [
            (97, 147), (107, 137), (126, 122), (160, 88), (185, 63), (233, -619085), (248, 0),
            (350, 157), (360, 147), (379, 128), (417, 94), (445, 66), (493, -619345), (511, 0),
            (613, 157), (623, 147), (642, 128), (680, 94), (708, 66), (756, -619608), (774, 0),
            (790, 7)])
        self.assertEqual([r["target_virtual_address"] for r in branches if r["displacement"] < 0],
                         [0x1AE8DB] * 3)
        self.assertEqual(branches[-1]["target_virtual_address"], END - 5)
        self.assertEqual(plan.image[-5:].hex(), "4883c428c3")

    def test_whole_function(self):
        body = COMMITTED.with_name("X64PresizeBodyBytes.v").read_text()
        check_literal(body, self.plan.image)
        self.assertEqual(render(self.plan, self.source), COMMITTED.read_bytes())
        for index in (0, PREFIX_SIZE, len(self.plan.image) - 1):
            changed = bytearray(self.plan.image)
            changed[index] ^= 1
            with self.subTest(index=index), self.assertRaisesRegex(ValueError, "fullPresizeBytes"):
                check_literal(body, changed)
        with self.assertRaisesRegex(ValueError, "expected one literal"):
            check_literal(body + body, self.plan.image)

    def test_rocq_prefix(self):
        src = (ASSEMBLY.parents[2] / "rocq/X64PresizeBytes.v").read_text()
        literal, = re.findall(r"^Definition presizeBytes : list Z :=\s*\[([\d;\s]+)\]\.", src, re.M)
        image = bytes(map(int, literal.split(";")))
        self.assertEqual((len(image), sha(image)), (83, PREFIX_SHA))
        self.assertEqual(image, self.plan.image[:PREFIX_SIZE])
        self.assertIn("BytesAt m (presizePC b) (map B presizeBytes)", src)
        ops = ["Bin Sub (Reg RSP) (Imm 40)", f"Mov64 (Reg R12) (RM (Mem (slot R15 {self.length})))",
               f"Shift Shr (Reg R12) (CImm {self.groups[0].shift})", "Lea R13 (slot R12 (-1))"]
        for s in SHIFTS:
            ops += ["Mov64 (Reg RAX) (RM (Reg R13))", f"Shift Shr (Reg RAX) (CImm {s})",
                    "Bin Or (Reg R13) (RM (Reg RAX))"]
        ops.append("Lea RBX (slot R13 1)")
        self.assertEqual(len(ops), PREFIX_STEPS)
        for row, op in zip(self.plan.rows, ops):
            i = row["image_offset"]
            n = row["next_image_offset"] - i
            self.assertIn(f"Lemma presize_op_{i} b : PresizeEncoding b {i} {n} ({op}).", src)
        self.assertEqual(self.plan.rows[PREFIX_STEPS]["source_line"], 168902)

    def test_rounding_boundaries(self):
        # Sample the wrapping arithmetic at and around powers of two for
        # each shift. The input lengths are unsigned 64-bit values.
        mask = (1 << 64) - 1
        for g in self.groups:
            for k in range(65):
                for delta in (-1, 0, 1, 1 << g.shift):
                    n = ((1 << k) + delta) & mask
                    arg = n >> g.shift
                    v = (arg - 1) & mask
                    for s in SHIFTS:
                        v |= v >> s
                    expected = 1 << (arg - 1).bit_length() if arg else 0
                    self.assertEqual((v + 1) & mask, expected)

    def test_mutations(self):
        plan = self.plan
        for i in range(len(plan.image)):
            changed = bytearray(plan.image)
            changed[i] ^= 1
            with self.subTest(byte=i), self.assertRaisesRegex(ValueError, "wrong presize bytes"):
                verify(changed, self.lines, SYMBOLS, plan)
        for i in range(len(self.lines)):
            changed = self.lines.copy()
            changed[i] += "x"
            with self.subTest(line=i), self.assertRaisesRegex(ValueError, "wrong presize assembly"):
                verify(plan.image, changed, SYMBOLS, plan)
        for symbol in SYMBOLS:
            changed = SYMBOLS.copy()
            changed[symbol] += 1
            with self.subTest(symbol=symbol), self.assertRaises(ValueError):
                verify(plan.image, self.lines, changed, plan)

    def test_relocations(self):
        for start, end in [(START, END), (RETURN, RETURN + len(RETURN_CODE))]:
            check_relocation(start - 8)
            check_relocation(end)
            for address in range(start - 7, end):
                with self.assertRaises(ValueError):
                    check_relocation(address)

    @unittest.skipUnless(ELF, "set X64_CHECKER_ELF to verify the pinned ELF")
    def test_elf(self):
        report = check(Path(ELF), ASSEMBLY)
        self.assertEqual(report["image_hex"], self.plan.image.hex())
        self.assertEqual(report["return_address_from_stack"], 0x1C2592)
        self.assertEqual(report["dynamic_relocations_inspected"], 35)
        self.assertFalse(report["proof_acceptance"])
        self.assertFalse(report["full_port_complete"])
        mapping = report["load_mapping"]
        delta = mapping["file_offset"] - mapping["virtual_address"]
        stores = bytearray(Path(ELF).read_bytes()[STORES + delta:TAIL + delta])
        lines = self.source[self.source.index("ca_setup:"):self.source.index("ca_abi_decline:")]
        stores[stores.index(bytes.fromhex("4989b0c8050000"))] ^= 1
        with self.assertRaisesRegex(ValueError, "wrong descriptor setup at 1480"):
            setup(stores, lines, self.length, self.groups)


if __name__ == "__main__":
    unittest.main()
