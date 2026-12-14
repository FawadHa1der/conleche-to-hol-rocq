"""Finite checks for the reserved-name guard and the first ROM traversal call."""
import json
from pathlib import Path
import re
import unittest

from inspect_x64_intern_entry import (
    FIRST_LINE, INTERN, LAST_LINE, RETURN, RETURN_CODE, ROCQ, STORES, SYMBOLS, TAIL,
    check, check_relocation, check_rocq, declarations, descriptor, read_staged, setup, verify,
)
from test_x64_check_mode import ASSEMBLY, ELF

STAGED = ASSEMBLY.parent / "staged"
IMAGE = bytes.fromhex(
    "4889e0492b47084883f8300f82f97afaff4883ec284983bf180a0000470f82f07afaff"
    "48c7c70000000049c7c03300000049c7c1010000004983ee010f82c87afaffe825c30400"
)


class InternEntryInspection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.fields, _ = read_staged(STAGED)
        cls.source = ASSEMBLY.read_text(encoding="ascii").splitlines()
        cls.lines = cls.source[FIRST_LINE-2:LAST_LINE+1]

    def test_staged(self):
        self.assertEqual(self.fields, (138, 1120, 2584))
        table = json.loads((STAGED / "checker-table.json").read_bytes())
        table["arrAt"][138][0] = 1250
        with self.assertRaises(ValueError):
            descriptor(table)
        raw = (STAGED / "checker-inlined.prog").read_bytes()
        for old in (b"(n64 128) (c 71)", b"rom_names_to ((c 0) (c 51) (c 1))",
                    b"fn intern_reserved_pins 0 5", b"fn rom_names_to 3 5"):
            with self.subTest(old=old), self.assertRaises(ValueError):
                declarations(raw.replace(old, b"skip"))

    def test_edges(self):
        rows = verify(IMAGE, self.lines, SYMBOLS, self.fields[2])
        self.assertEqual([r["image_offset"] for r in rows],
                         [0, 3, 7, 11, 17, 21, 29, 35, 42, 49, 56, 60, 66])
        self.assertEqual([(r["displacement"], r["target_virtual_address"])
                          for r in rows if "displacement" in r],
                         [(-361735, 0x1AE8D2), (-361744, 0x1AE8DB),
                          (-361784, 0x1AE8D2), (312101, 0x253134)])
        self.assertEqual(INTERN + rows[-1]["next_image_offset"], RETURN)

    def test_rocq(self):
        source = ROCQ.read_text()
        check_rocq(source, IMAGE)
        self.assertIn("BytesAt m (internPC b) (map B internEntryBytes)", source)
        self.assertIn(f"Definition afterRomNamesCall b := internEntryOffset b {RETURN - INTERN}.", source)
        bounds = re.findall(r"^Lemma intern_entry_op_\d+ b : InternEntryEncoding b (\d+) (\d+) ", source, re.M)
        rows = verify(IMAGE, self.lines, SYMBOLS, self.fields[2])
        self.assertEqual([(int(i), int(n)) for i, n in bounds],
                         [(r["image_offset"], r["next_image_offset"] - r["image_offset"]) for r in rows])
        with self.assertRaisesRegex(ValueError, "internEntryBytes"):
            check_rocq(source, IMAGE[:-1])

    def test_mutations(self):
        for i in range(len(IMAGE)):
            altered = bytearray(IMAGE)
            altered[i] ^= 1
            with self.subTest(byte=i), self.assertRaises(ValueError):
                verify(altered, self.lines, SYMBOLS, self.fields[2])
        for i in range(len(self.lines)):
            wrong = self.lines.copy()
            wrong[i] += "x"
            with self.subTest(line=i), self.assertRaises(ValueError):
                verify(IMAGE, wrong, SYMBOLS, self.fields[2])
        for name, value in SYMBOLS.items():
            with self.subTest(symbol=name), self.assertRaises(ValueError):
                verify(IMAGE, self.lines, {**SYMBOLS, name: value + 1}, self.fields[2])

    def test_relocations(self):
        check_relocation(INTERN - 8)
        check_relocation(RETURN + len(RETURN_CODE))
        for pos in range(INTERN - 7, RETURN + len(RETURN_CODE)):
            with self.subTest(address=pos), self.assertRaises(ValueError):
                check_relocation(pos)

    @unittest.skipUnless(ELF, "set X64_CHECKER_ELF to verify the pinned ELF")
    def test_elf(self):
        report = check(Path(ELF), ASSEMBLY)
        self.assertEqual(report["image_hex"], IMAGE.hex())
        self.assertEqual(report["return_address"], 0x206E0F)
        self.assertEqual(report["dynamic_relocations_inspected"], 35)
        self.assertEqual(report["arguments"], [0, 51, 1])
        self.assertFalse(report["proof_acceptance"])
        self.assertFalse(report["full_port_complete"])
        mapping = report["load_mapping"]
        delta = mapping["file_offset"] - mapping["virtual_address"]
        stores = bytearray(Path(ELF).read_bytes()[delta + STORES:delta + TAIL])
        lines = self.source[self.source.index("ca_setup:"):self.source.index("ca_abi_decline:")]
        stores[stores.index(bytes.fromhex("498980180a0000"))] ^= 1
        with self.assertRaisesRegex(ValueError, "wrong setup at 2584"):
            setup(stores, lines, self.fields)
