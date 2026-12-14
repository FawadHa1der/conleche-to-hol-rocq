"""Local and ELF checks of rom_names_to through its tail jump and return."""
from pathlib import Path
import re
import unittest

from inspect_x64_rom_names import (
    END, END_LINE, FIRST_LINE, READER_SHA, ROCQ, START, SYMBOLS, check, check_relocation,
    check_rocq, declaration, path_counts, verify,
)
from test_x64_check_mode import ASSEMBLY, ELF

IMAGE = bytes.fromhex(
    "4889e0492b47084883f8300f828db7f5ff4883ec2848893c244c894424084c894c2410"
    "48837c2408007508488b0424eb70eb00488b3c244983ee010f825db7f5ffe801fcffff"
    "488944241848893c24488b442418488b4c2410493b8f180a00000f8341b7f5ff498b9760040000488904ca"
    "488b3c244c8b4424084983e8014c8b4c24104983c1014983ee010f820db7f5ff4883c428e966ffffff"
    "48c7c0000000004883c428c3"
)


class RomNamesInspection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lines = ASSEMBLY.read_text(encoding="ascii").splitlines()[FIRST_LINE-1:END_LINE]

    def test_staged(self):
        for name in READER_SHA:
            raw = (ASSEMBLY.parent / "staged" / name).read_bytes()
            self.assertEqual(declaration(raw, name),
                             "99257d35992c4c6b2c1682b7adaf1649fd56096eecb7611474a59b3c888898ed")
            for old in (b"fn rom_name 1 ", b"call (3 0) rom_name", b"s64 128 (v 2) (v 3)",
                        b"call (4) rom_names_to"):
                with self.subTest(program=name, old=old), self.assertRaises(ValueError):
                    declaration(raw.replace(old, b"missing"), name)

    def test_control(self):
        rows, labels = verify(IMAGE, self.lines, SYMBOLS, 1120, 2584)
        self.assertEqual(labels[".Lca_rom_names_to_1E"], START + 51)
        self.assertEqual(labels[".Lca_rom_names_to_1X"], START + 51)
        self.assertEqual(labels[".Lca_rom_names_to_0R"], START + 161)
        self.assertEqual([(r["image_offset"], r["displacement"]) for r in rows if "displacement" in r],
                         [(11, -673907), (41, 8), (47, 112), (49, 0), (59, -673955),
                          (65, -1023), (96, -673983), (139, -674035), (149, -154)])
        counts = path_counts(rows)
        self.assertEqual(counts["zero_count"], 14)
        self.assertEqual(counts["positive_iteration_excluding_reader"], 31)
        self.assertEqual(counts["reader_return_offset"], 70)
        rows[9]["target_virtual_address"] = START
        with self.assertRaisesRegex(ValueError, "invalid traversal path"):
            path_counts(rows)

    def test_rocq(self):
        source = ROCQ.read_text()
        check_rocq(source, IMAGE)
        self.assertIn("BytesAt m (romNamesPC b) (map B romNamesBytes)", source)
        self.assertIn("Definition afterRomNameCall b := romNamesOffset b 70.", source)
        bounds = re.findall(r"^Lemma rom_names_op_\d+ b : RomNamesEncoding b (\d+) (\d+) ", source, re.M)
        rows, _ = verify(IMAGE, self.lines, SYMBOLS, 1120, 2584)
        self.assertEqual([(int(i), int(n)) for i, n in bounds],
                         [(r["image_offset"], r["next_image_offset"] - r["image_offset"]) for r in rows])
        with self.assertRaisesRegex(ValueError, "romNamesBytes"):
            check_rocq(source, IMAGE[:-1])

    def test_mutations(self):
        for i in range(len(IMAGE)):
            changed = bytearray(IMAGE)
            changed[i] ^= 1
            with self.subTest(index=i), self.assertRaises(ValueError):
                verify(changed, self.lines, SYMBOLS, 1120, 2584)
        for i in range(len(self.lines)):
            lines = self.lines.copy()
            lines[i] += "x"
            with self.subTest(line=i), self.assertRaises(ValueError):
                verify(IMAGE, lines, SYMBOLS, 1120, 2584)
        for name, value in SYMBOLS.items():
            with self.subTest(symbol=name), self.assertRaises(ValueError):
                verify(IMAGE, self.lines, {**SYMBOLS, name: value + 1}, 1120, 2584)
        for base, length in ((1112, 2584), (1120, 2592)):
            with self.assertRaises(ValueError):
                verify(IMAGE, self.lines, SYMBOLS, base, length)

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
        self.assertEqual(report["instructions"][16]["target_virtual_address"], 0x252D7B)
        self.assertEqual(report["instructions"][33]["target_virtual_address"], START)
        self.assertEqual(report["dynamic_relocations_inspected"], 35)
        self.assertFalse(report["proof_acceptance"])
        self.assertFalse(report["full_port_complete"])
