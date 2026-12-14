"""Regression and corruption checks for the pin prefix inside check_a."""
import json
from pathlib import Path
import re
import unittest

from inspect_x64_pin_loop import (
    END, EXIT, FIRST_LINE, HEAD, IMAGE_SHA, LAST_LINE, LIMIT, PIN_SHA, RETURN,
    STORES, SYMBOLS, TAIL, check, check_relocation, offsets, read_staged, setup,
    sha, source_pins, success_segments, verify,
)
from test_x64_check_mode import ASSEMBLY, ELF

STAGED = ASSEMBLY.parent / "staged"
IMAGE = bytes.fromhex(
    "488944241048c74424280000000048c74424280000000048c74424280000000048c744242800000000"
    "4981bfd00500007f5300007307e9bfc3feffeb6548817c24287f5300007351488b442428493b87d005"
    "00000f83a0c3feff498b4f18480fb60401488b4c24284881f97f5300000f8385c3feff490fb68c0f03"
    "5400004839c80f8573c3feff4883442428014983ee010f825ac3feffeba448c7442410000000004983"
    "ee010f8245c3feffe8a7340800"
)


class PinInspection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.fields, cls.rom = read_staged(STAGED)
        cls.source = ASSEMBLY.read_text(encoding="ascii").splitlines()
        cls.lines = cls.source[FIRST_LINE-1:LAST_LINE]

    def test_setup_offsets(self):
        self.assertEqual(self.fields, (24, 1488, 4408, 17099))
        self.assertEqual(len(self.rom[17099:]), LIMIT)
        self.assertEqual(sha(self.rom[17099:]), PIN_SHA)
        table = json.loads((STAGED / "checker-table.json").read_bytes())
        damaged = dict(table, rom=table["rom"][:-2] + "00")
        with self.assertRaisesRegex(ValueError, "pin suffix"):
            offsets(damaged, self.rom[17099:])
        table["arrAt"][1][0] = 243
        with self.assertRaisesRegex(ValueError, "wrong ABI table"):
            offsets(table, self.rom[17099:])

    def test_staged_changes(self):
        source = (STAGED / "checker-inlined.prog").read_bytes()
        for old, new in [(b"ldc 1 (v 5)", b"ldc 6 (v 5)"), (b"n8 244) (c 21375", b"n8 243) (c 21375"),
                         (b"l8 244 (v 5)", b"l8 244 (v 4)"), (b"data 1 0100", b"data 1 0101")]:
            changed = source.replace(old, new)
            with self.subTest(old=old), self.assertRaises(ValueError):
                source_pins(changed, True)

    def test_edges(self):
        self.assertEqual(len(IMAGE), END - RETURN)
        self.assertEqual(sha(IMAGE), IMAGE_SHA)
        rows, labels = verify(IMAGE, self.lines, SYMBOLS, self.fields)
        self.assertEqual(len(rows), 30)
        self.assertEqual((labels[HEAD], labels[EXIT]), (RETURN + 61, RETURN + 153))
        self.assertEqual([(r["image_offset"], r["displacement"]) for r in rows if "displacement" in r],
                         [(52, 7), (54, -80961), (59, 101), (70, 81), (84, -80992), (111, -81019),
                          (129, -81037), (145, -81062), (151, -92), (166, -81083), (172, 537767)])
        self.assertEqual(success_segments(rows, labels), (7, 17, 6))
        self.assertEqual(rows[-1]["target_virtual_address"], 2382393)
        rows[-1]["target_virtual_address"] = RETURN
        with self.assertRaisesRegex(ValueError, "invalid pin path"):
            success_segments(rows, labels)

    def test_rocq_literal_and_boundaries(self):
        src = (ASSEMBLY.parents[2] / "rocq/X64CheckAPinBytes.v").read_text()
        literal, = re.findall(r"^Definition checkAPinBytes : list Z :=\s*\[([\d;\s]+)\]\.", src, re.M)
        self.assertEqual(bytes(map(int, literal.split(";"))), IMAGE)
        self.assertIn("BytesAt m (afterCapCall b) (map B checkAPinBytes)", src)
        rows, labels = verify(IMAGE, self.lines, SYMBOLS, self.fields)
        boundaries = re.findall(r"^Lemma pin_op_\d+ b : PinEncoding b (\d+) (\d+) ", src, re.M)
        self.assertEqual([(int(i), int(n)) for i, n in boundaries],
                         [(r["image_offset"], r["next_image_offset"] - r["image_offset"]) for r in rows])
        for name, address in labels.items():
            self.assertIn(f'String.eqb name "{name}" then pinOffset b {address - RETURN}', src)
        self.assertIn(f'presizePC b := W (b + {SYMBOLS["ca_f_presize_tables"]})', src)

    def test_mutations(self):
        for i in range(len(IMAGE)):
            changed = bytearray(IMAGE)
            changed[i] ^= 1
            with self.subTest(byte=i), self.assertRaises(ValueError):
                verify(changed, self.lines, SYMBOLS, self.fields)
        for i in range(len(self.lines)):
            changed = self.lines.copy()
            changed[i] += "x"
            with self.subTest(line=i), self.assertRaises(ValueError):
                verify(IMAGE, changed, SYMBOLS, self.fields)
        for symbol in SYMBOLS:
            wrong = SYMBOLS.copy()
            wrong[symbol] += 1
            with self.subTest(symbol=symbol), self.assertRaises(ValueError):
                verify(IMAGE, self.lines, wrong, self.fields)

    def test_relocations(self):
        check_relocation(RETURN - 8)
        check_relocation(END)
        for address in range(RETURN - 7, END):
            with self.assertRaises(ValueError):
                check_relocation(address)

    @unittest.skipUnless(ELF, "set X64_CHECKER_ELF to verify the pinned ELF")
    def test_elf(self):
        report = check(Path(ELF), ASSEMBLY)
        self.assertEqual(report["image_hex"], IMAGE.hex())
        self.assertEqual(report["success_steps"], 363388)
        self.assertEqual(report["dynamic_relocations_inspected"], 35)
        self.assertFalse(report["proof_acceptance"])
        self.assertFalse(report["full_port_complete"])
        mapping = report["load_mapping"]
        delta = mapping["file_offset"] - mapping["virtual_address"]
        stores = bytearray(Path(ELF).read_bytes()[STORES + delta:TAIL + delta])
        stores[-1] ^= 1
        lines = self.source[self.source.index("ca_setup:"):self.source.index("ca_abi_decline:")-3]
        with self.assertRaisesRegex(ValueError, "wrong setup ROM stores"):
            setup(stores, lines, self.fields, self.rom)


if __name__ == "__main__":
    unittest.main()
