"""Static checks of all find/insert alternatives in ca_f_intern_nanon."""
import json
from pathlib import Path
import re
import unittest

from inspect_x64_intern_nanon import (
    END, END_LINE, FIRST_LINE, ROCQ, START, STORES, SYMBOLS, TAIL, check, check_relocation,
    check_rocq, declaration, descriptor, paths, read_staged, setup, verify, verify_block,
)
from test_x64_check_mode import ASSEMBLY, ELF

STAGED = ASSEMBLY.parent / "staged"
IMAGE = bytes.fromhex(
    "4889e0492b4708483d100100000f82c784faff4883ec3048b825232284e49cf2cb48890424"
    "48c7c7000000004c8b04244983ee010f82a084faffe8d2ee0100488944241048897c24184c894424204c894c2428"
    "48837c241000741348c7c0000000004803442418e9c0000000eb00498b8748a800004883f800747c"
    "48c7c7010000004c8b04244983ee010f824a84faffe87cee0100488944241048897c24184c894424204c894c2428"
    "48837c241000741348b800000080000000004803442418eb6aeb00"
    "48c7c7010000004c8b4424204983ee010f820084faffe891ef0100488944241848b800000080000000004803442418eb37eb00"
    "48c7c7000000004c8b4424204983ee010f82cd83faffe85eef0100488944241848c7c0000000004803442418eb07"
    "48c7c0000000004883c430c3"
)


class InternNanonInspection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.functions, cls.fields = read_staged(STAGED)
        cls.source = ASSEMBLY.read_text(encoding="ascii").splitlines()
        cls.lines = cls.source[FIRST_LINE-1:END_LINE]

    def test_staged(self):
        self.assertEqual(self.fields, (1472, 2936, 43072, 256))
        self.assertEqual(self.functions[824], "68a22bc80a09211e2018c6ac34b7c6969bb8b6c122a3df5e75b156edd106b82d")
        table = json.loads((STAGED / "checker-table.json").read_bytes())
        table["tbl"][1] += 8
        with self.assertRaises(ValueError):
            descriptor(table)
        for program in ("checker.prog", "checker-inlined.prog"):
            raw = (STAGED / program).read_bytes()
            for old in (b"14695981039346656037", b"l64 1 (c 1)", b"2147483648", b"fn nanon_find 2 10",
                        b"fn nanon_push 2 25", b"nanon_find ((c 0) (v 0))", b"nanon_push ((c 1) (v 4))"):
                with self.subTest(program=program, old=old), self.assertRaises(ValueError):
                    declaration(raw.replace(old, b"changed"))

    def test_edges(self):
        rows, labels = verify(IMAGE, self.lines, SYMBOLS, 43080)
        self.assertEqual(labels[".Lca_intern_nanon_0R"], START + 300)
        self.assertEqual([(r["image_offset"], r["displacement"]) for r in rows if "displacement" in r],
                         [(13, -359225), (52, -359264), (58, 126674), (89, 19), (103, 192), (108, 0),
                          (121, 124), (138, -359350), (144, 126588), (175, 19), (192, 106), (194, 0),
                          (212, -359424), (218, 126865), (243, 55), (245, 0), (263, -359475),
                          (269, 126814), (291, 7)])
        self.assertEqual(paths(rows), {
            "low_hit": {"wrapper_steps": 23, "call_offsets": [58]},
            "low_push": {"wrapper_steps": 32, "call_offsets": [58, 269]},
            "high_hit": {"wrapper_steps": 37, "call_offsets": [58, 144]},
            "high_push": {"wrapper_steps": 43, "call_offsets": [58, 144, 218]},
        })
        rows[17]["target_virtual_address"] = START
        with self.assertRaisesRegex(ValueError, "invalid interner path"):
            paths(rows)

    def test_repeated_displacements(self):
        plan = [("eb", "jmp A"), ("", "A:"), ("eb", "jmp B"), ("", "B:"), ("c3", "ret")]
        lines = [line for _, line in plan]
        image = bytes.fromhex("eb00eb00c3")
        rows, labels = verify_block(image, lines, 11, 1, {}, plan, {"eb": 1})
        self.assertEqual(labels, {"A": 13, "B": 15})
        self.assertEqual([r["target_virtual_address"] for r in rows[:2]], [13, 15])
        with self.assertRaisesRegex(ValueError, "wrong signed target"):
            verify_block(bytes.fromhex("eb02eb00c3"), lines, 11, 1, {}, plan, {"eb": 1})
        with self.assertRaisesRegex(ValueError, "incomplete transfer"):
            verify_block(image[:3], lines, 11, 1, {}, plan, {"eb": 1})

    def test_rocq(self):
        source = ROCQ.read_text()
        check_rocq(source, IMAGE)
        self.assertIn("BytesAt m (anonPC b) (map B internNanonBytes)", source)
        self.assertIn("Definition afterNanonFind b := internNanonOffset b 63.", source)
        bounds = re.findall(r"^Lemma intern_nanon_op_\d+ b : InternNanonEncoding b (\d+) (\d+) ", source, re.M)
        rows, _ = verify(IMAGE, self.lines, SYMBOLS, 43080)
        self.assertEqual([(int(i), int(n)) for i, n in bounds],
                         [(r["image_offset"], r["next_image_offset"] - r["image_offset"]) for r in rows])
        with self.assertRaisesRegex(ValueError, "internNanonBytes"):
            check_rocq(source, IMAGE[:-1])

    def test_mutations(self):
        for i in range(len(IMAGE)):
            changed = bytearray(IMAGE)
            changed[i] ^= 1
            with self.subTest(byte=i), self.assertRaises(ValueError):
                verify(changed, self.lines, SYMBOLS, 43080)
        for i in range(len(self.lines)):
            lines = self.lines.copy()
            lines[i] += "x"
            with self.subTest(line=i), self.assertRaises(ValueError):
                verify(IMAGE, lines, SYMBOLS, 43080)
        for key, value in SYMBOLS.items():
            with self.subTest(symbol=key), self.assertRaises(ValueError):
                verify(IMAGE, self.lines, {**SYMBOLS, key: value + 1}, 43080)
        with self.assertRaises(ValueError):
            verify(IMAGE, self.lines, SYMBOLS, 43072)

    def test_relocations(self):
        check_relocation(START - 8)
        check_relocation(END)
        for pos in range(START - 7, END):
            with self.subTest(address=pos), self.assertRaises(ValueError):
                check_relocation(pos)

    @unittest.skipUnless(ELF, "set X64_CHECKER_ELF to verify the pinned ELF")
    def test_elf(self):
        report = check(Path(ELF), ASSEMBLY)
        self.assertEqual(report["image_hex"], IMAGE.hex())
        self.assertEqual(report["dynamic_relocations_inspected"], 35)
        self.assertEqual(report["tier_flag_disp"], 43080)
        self.assertEqual(report["seed"], 0xCBF29CE484222325)
        self.assertFalse(report["proof_acceptance"])
        self.assertFalse(report["full_port_complete"])
        mapping = report["load_mapping"]
        delta = mapping["file_offset"] - mapping["virtual_address"]
        stores = bytearray(Path(ELF).read_bytes()[delta + STORES:delta + TAIL])
        lines = self.source[self.source.index("ca_setup:"):self.source.index("ca_abi_decline:")]
        stores[stores.index(bytes.fromhex("498980c0050000"))] ^= 1
        with self.assertRaisesRegex(ValueError, "wrong setup at 1472"):
            setup(stores, lines, self.fields)
