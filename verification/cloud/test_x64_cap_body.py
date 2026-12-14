"""Finite cap_check regression tests. X64_CHECKER_ELF enables ELF comparison."""
from collections import Counter
import json
import os
from pathlib import Path
import unittest

from inspect_x64_cap_body import (
    ABORT, CAP, END, END_LINE, FIRST_LINE, IMAGE_SHA, RETURN, SYMBOLS, TAIL,
    check, check_relocation, declaration, guards, layout, passes, read_guards, sha,
    table_positions, verify,
)

ARTIFACT = Path(__file__).resolve().parents[2] / "con-agua-hol-light/artifact"
ASSEMBLY = ARTIFACT / "checker.s"
STAGED = ARTIFACT / "staged"
ELF = os.environ.get("X64_CHECKER_ELF")


class CapacityBody(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.guards = read_guards(STAGED)
        cls.plan = layout(cls.guards)
        cls.lines = ASSEMBLY.read_text(encoding="ascii").splitlines()[FIRST_LINE-1:END_LINE]

    def test_function_and_return(self):
        body = self.plan.image
        self.assertEqual(len(body), 6615)
        self.assertEqual(sha(body), IMAGE_SHA)
        self.assertEqual(verify(body, self.lines, SYMBOLS, self.plan), 968)
        self.assertEqual(len(self.plan.successors), 969)
        self.assertEqual(self.plan.labels, {"ca_f_cap_check": CAP, "ca_f_caps_eq": END,
                         ".Lca_cap_check_0Z": CAP + 6603, ".Lca_cap_check_0R": CAP + 6610})
        self.assertEqual(body[:4].hex(), "4883ec08")
        self.assertEqual(body[6594:].hex(), "48c7c000000000eb0748c7c0000000004883c408c3")
        self.assertEqual(body[6601:6603], b"\xeb\x07")
        self.assertEqual(6603 + int.from_bytes(body[6602:6603], "little", signed=True), 6610)

    def test_slots_and_control(self):
        rows = self.plan.rows
        self.assertEqual(Counter((r[2], r[4]) for r in rows[:181]),
                         {("plain", 0): 108, ("plain", 1): 35, ("cons", 0): 19, ("cons", 1): 19})
        self.assertEqual(sum(r[-1] for r in rows[:181]), 943)
        self.assertEqual([(r[2], r[3], bool(r[4])) for r in rows[181:]], TAIL)
        self.assertEqual([r[0] for r in rows[181:]], [6453, 6477, 6498, 6519, 6549])
        self.assertEqual([r[5] for r in rows[181:]], [2936, 2424, 2432, 1496, 1496])
        self.assertEqual([r[7] for r in rows[181:]], [3, 3, 3, 4, 7])
        self.assertEqual(len(self.plan.branches), 187)
        for i, (offset, line, kind, array, high, disp, rel, steps) in enumerate(rows):
            after = rows[i+1][0] if i+1 < len(rows) else 6594
            self.assertEqual(self.lines[line - FIRST_LINE], "movq $576, %rbx")
            self.assertEqual(self.plan.branches[after - 6], ("ca_abort", 4))
            self.assertEqual(int.from_bytes(self.plan.image[after-4:after], "little", signed=True), rel)
            self.assertEqual(CAP + after + rel, ABORT)
            self.assertEqual(self.lines[line + steps - 1 - FIRST_LINE],
                             {"minimum": "jb", "nonzero": "je"}.get(kind, "jbe") + " ca_abort")
            if i < 181:
                self.assertEqual((after - offset, steps), {
                    ("plain", 0): (30, 4), ("plain", 1): (45, 7),
                    ("cons", 0): (37, 6), ("cons", 1): (49, 8),
                }[kind, high])
        cells = {r[5] + 8*r[4] for r in rows[:181]}
        self.assertEqual(cells, set(range(1496, 2944, 8)))

    def test_abi_and_unsigned_boundaries(self):
        for g in self.guards:
            self.assertEqual(g.abi_size, 256 if g.array == 1 and not g.high else 1 << 32)
            self.assertTrue(passes(g.kind, g.abi_size))
        for kind, first, last in [("plain", 0, (1 << 62) - 1), ("cons", 18, (1 << 61) - 1),
                                  ("minimum", 256, (1 << 64) - 1), ("nonzero", 1, (1 << 64) - 1),
                                  ("pool", 0, (1 << 40) - 1)]:
            for n in {0, first-1, first, last, last+1, (1 << 64)-1}:
                if 0 <= n < 1 << 64:
                    self.assertEqual(passes(kind, n), first <= n <= last)
                else:
                    with self.assertRaises(ValueError):
                        passes(kind, n)

    def test_reject_mutations_including_skipped_instruction(self):
        body = self.plan.image
        for i in range(len(body)):
            edited = bytearray(body)
            edited[i] ^= 0x80
            with self.assertRaises(ValueError):
                verify(edited, self.lines, SYMBOLS, self.plan)
        for edited in (body[:-1], body + b"\x00", body[:6603] + body[6610:]):
            with self.assertRaises(ValueError):
                verify(edited, self.lines, SYMBOLS, self.plan)
        for i in range(len(self.lines)):
            lines = self.lines.copy()
            lines[i] = "nop"
            with self.assertRaises(ValueError):
                verify(body, lines, SYMBOLS, self.plan)
        for name, address in SYMBOLS.items():
            with self.assertRaises(ValueError):
                verify(body, self.lines, {**SYMBOLS, name: address+1}, self.plan)
        labels = dict(self.plan.labels)
        labels[".Lca_cap_check_0R"] -= 7
        with self.assertRaisesRegex(ValueError, "branch destination"):
            verify(body, self.lines, SYMBOLS, self.plan._replace(labels=labels))

    def test_reject_changed_staged_syntax_or_position(self):
        table = json.loads((STAGED / "checker-table.json").read_bytes())
        body = declaration((STAGED / "checker.prog").read_bytes())
        for old, new in [("(n64 0)", "(n64 1)"), ("(n64t 0 (c 1))", "(n64t 0 (c 0))"),
                         ("(c 18)", "(c 17)"), ("(c 576)", "(c 575)"),
                         ("(c 256)", "(c 255)"), ("(n64 68)", "(n64 67)"),
                         ("1099511627776", "1099511627777"), ("(ret (c 0))", "(ret (c 1))")]:
            with self.subTest(change=old), self.assertRaises(ValueError):
                guards(body.replace(old, new, 1), table)
        table["arrAt"][2], table["arrAt"][3] = table["arrAt"][3], table["arrAt"][2]
        with self.assertRaisesRegex(ValueError, "descriptor position"):
            table_positions(table)

    def test_relocation_extent(self):
        for pos in (CAP - 8, END):
            check_relocation(pos)
        for pos in (CAP - 7, CAP, CAP + 6453, CAP + 6603, END - 1):
            with self.assertRaises(ValueError):
                check_relocation(pos)

    @unittest.skipUnless(ELF, "set X64_CHECKER_ELF for actual ELF comparison")
    def test_pinned_elf(self):
        report = check(Path(ELF), ASSEMBLY)
        self.assertEqual(report["image_file_offset"], 0x1BCB7F)
        self.assertEqual(report["return_address_from_stack"], RETURN)
        self.assertEqual(RETURN, 0x1C24E1)
        self.assertEqual(report["dynamic_relocations_inspected"], 35)
        self.assertEqual(report["dynamic_relocations_in_image"], 0)
        self.assertEqual(report["abort_mnemonics"], {"jbe": 183, "jb": 1, "je": 2})
        self.assertEqual(report["groups"], self.plan.rows)
        self.assertEqual(report["success_byte_ranges"], [[0, 6603], [6610, 6615]])
        self.assertFalse(report["full_port_complete"])
        self.assertFalse(report["proof_acceptance"])


if __name__ == "__main__":
    unittest.main()
