"""Pinned and negative checks of every nanon_find instruction and branch."""
import json
from pathlib import Path
import unittest

from inspect_x64_nanon_find import (
    END, END_LINE, FIRST_LINE, ROCQ, SLOT, START, SYMBOLS, check, check_relocation, check_rocq,
    declaration, descriptors, probe_paths, read_staged, verify,
)
from test_x64_check_mode import ASSEMBLY, ELF

STAGED = ASSEMBLY.parent / "staged"
FIELDS = (552, 2016, 43568)
IMAGE = bytes.fromhex(
    "4883ec584889fe4883e60148893c2449c7c4000000004d8b94f7280200004d8b124983c2084d8b9cf7280200004d8b5b"
    "08498d430248894424404d8b8f30aa00004c0faf0c2448b8157c4a7fb979379e490fafc049bd157c4a7fb979379e4d0f"
    "afe849c1ed204c31e84d89d549f7e54989d548c7c7000000004d39d40f83b70000004d89eb49d1e34c035c24404d3b9c"
    "f7e00700000f833795f8ff498b9cf7280200004a8b1cdb4c39cb771b48c7c7000000004d89e84d89e148c7c000000000"
    "e995000000eb004c29cb498d4301493b84f7e00700000f83f694f8ff498b8cf728020000488b04c14839f87515488d7b"
    "ff4d89e84d89e148c7c001000000eb5aeb00498d4501498d4d014c39d148c7c10000000048c7c201000000480f42ca48"
    "0fafc14989c54983c4014983ee010f829594f8ffe940ffffffe99494f8ff48c7c00000000048c7c70000000049c7c000"
    "00000049c7c1000000004883c458c3"
)


class NanonFindInspection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lines = ASSEMBLY.read_text(encoding="ascii").splitlines()[FIRST_LINE-1:END_LINE]

    def test_staged(self):
        function, (table, tiers) = read_staged(STAGED)
        self.assertEqual(function, "d1855f6f062d53e062fdfe02e034c9f39c239fa8ae556e01fe47bd2195ee7d12")
        self.assertEqual(table, (1472, 2936, 43072, 256))
        self.assertEqual(tiers, [(552, 2016, 67 * SLOT, 1 << 32), (560, 2024, 68 * SLOT, 1 << 32)])
        for name in ("checker.prog", "checker-inlined.prog"):
            raw = (STAGED / name).read_bytes()
            for old in (b"nanon_find 2 10", b"l64t 34", b"l64 1 (c 62)", b"11400714819323198485",
                        b"cmp ule (v 5) (v 6)", b"w ult (b add (v 3) (c 1))", b"b mulhi"):
                with self.subTest(name=name, old=old), self.assertRaises(ValueError):
                    declaration(raw.replace(old, b"changed"))

    def test_descriptors(self):
        for tier in range(2):
            table = json.loads((STAGED / "checker-table.json").read_bytes())
            table["arrAt"][67+tier][1] = not tier
            with self.assertRaises(ValueError):
                descriptors(table)
            table = json.loads((STAGED / "checker-table.json").read_bytes())
            table["mins"].remove([68+tier, 2])
            with self.assertRaisesRegex(ValueError, "array 34"):
                descriptors(table)

    def test_edges(self):
        rows, labels = verify(IMAGE, self.lines, SYMBOLS, FIELDS)
        self.assertEqual(labels[".Lca_nanon_find_221H"], START + 121)
        self.assertEqual(labels[".Lca_nanon_find_0R"], START + 346)
        self.assertEqual([(r["image_offset"], r["displacement"]) for r in rows if "displacement" in r],
                         [(124, 183), (149, -486089), (170, 27), (192, 149), (197, 0),
                          (214, -486154), (235, 21), (254, 90), (256, 0), (302, -486251),
                          (308, -192), (313, -486252)])
        self.assertEqual(probe_paths(rows), {
            "full": 3, "slot_bound": 7, "miss": 18, "key_bound": 15,
            "hit": 26, "collision": 31, "exhausted": 30,
        })
        rows[66]["target_virtual_address"] += 1
        with self.assertRaisesRegex(ValueError, "wrong probe exit"):
            probe_paths(rows)

    def test_rocq(self):
        rows, _ = verify(IMAGE, self.lines, SYMBOLS, FIELDS)
        source = ROCQ.read_text()
        check_rocq(source, IMAGE, rows)
        self.assertIn("BytesAt m (nanonFindPC b) (map B nanonFindBytes)", source)
        with self.assertRaisesRegex(ValueError, "nanonFindBytes"):
            check_rocq(source, IMAGE[:-1], rows)
        for old, new in [("NanonFindEncoding b 22 8", "NanonFindEncoding b 22 7"),
                         ('JumpIf CAE "ca_error"', 'JumpIf CB "ca_error"'),
                         ("then nanonFindOffset b 121", "then nanonFindOffset b 122"),
                         ("Lemma nanon_find_op_350", "Lemma nanon_find_old_350")]:
            with self.subTest(old=old), self.assertRaises(ValueError):
                check_rocq(source.replace(old, new), IMAGE, rows)

    def test_mutations(self):
        for i in range(len(IMAGE)):
            changed = bytearray(IMAGE)
            changed[i] ^= 1
            with self.subTest(byte=i), self.assertRaises(ValueError):
                verify(changed, self.lines, SYMBOLS, FIELDS)
        for i in range(len(self.lines)):
            lines = self.lines.copy()
            lines[i] += "x"
            with self.subTest(line=i), self.assertRaises(ValueError):
                verify(IMAGE, lines, SYMBOLS, FIELDS)
        for key, value in SYMBOLS.items():
            with self.subTest(symbol=key), self.assertRaises(ValueError):
                verify(IMAGE, self.lines, {**SYMBOLS, key: value + 1}, FIELDS)
        for i in range(3):
            changed = list(FIELDS)
            changed[i] += 8
            with self.assertRaises(ValueError):
                verify(IMAGE, self.lines, SYMBOLS, changed)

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
        self.assertEqual(report["entry_steps"], 24)
        self.assertEqual(report["bias_disp"], 43568)
        self.assertEqual(report["multiplier"], 0x9E3779B97F4A7C15)
        self.assertFalse(report["proof_acceptance"])
        self.assertFalse(report["full_port_complete"])
