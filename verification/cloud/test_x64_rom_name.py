"""Static tests of both initial rom_name paths and the staged pin tags."""
from pathlib import Path
import re
import unittest

from inspect_x64_rom_name import (
    AFTER_PARENT, ANON, END, EPILOGUE, FIRST_LINE, LAST_LINE, READER_SHA, ROCQ, START,
    SYMBOLS, WRAPPER, check, check_relocation, check_rocq, declarations, first_calls, read_staged, verify,
)
from test_x64_check_mode import ASSEMBLY, ELF

STAGED = ASSEMBLY.parent / "staged"
IMAGE = bytes.fromhex(
    "4889e0492b47084883f8780f8246bbf5ff4883ec7048893c24488b0424493b87d00500000f8336bbf5ff"
    "498b4f18480fb60401488944240848837c240800753d4983ee010f820dbbf5ffe82e36fbff"
    "488944241048b80000000001000000483b4424100f86f7baf5ff488b3c244883c701488b442410e939030000eb00"
    "488b3c244883c7014983ee010f82c8baf5ffe86cffffff"
)


class RomNameInspection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lines = ASSEMBLY.read_text(encoding="ascii").splitlines()[FIRST_LINE-1:LAST_LINE]
        cls.pins, cls.anon, cls.fields = read_staged(STAGED)

    def test_staged(self):
        self.assertEqual(self.fields, (24, 1488, 4408, 17099))
        self.assertEqual(self.anon, "68a22bc80a09211e2018c6ac34b7c6969bb8b6c122a3df5e75b156edd106b82d")
        for name in READER_SHA:
            raw = (STAGED / name).read_bytes()
            pins, _ = declarations(raw, name)
            self.assertEqual(pins[:12], bytes.fromhex("010002000000000000004571"))
            ref = b"1" if name == "checker-inlined.prog" else b"6"
            for old in (b"data " + ref + b" 0100", b"fn intern_nanon 0 6", b"call (2) intern_nanon ()",
                        b"l8 244 (v 0)", b"call (2 3) rom_name "):
                with self.subTest(program=name, pattern=old), self.assertRaises(ValueError):
                    declarations(raw.replace(old, b"changed"), name)

    def test_control(self):
        rows, labels = verify(IMAGE, self.lines, SYMBOLS, *self.fields[:2])
        self.assertEqual(labels[".Lca_rom_name_21E"], START + 125)
        self.assertEqual(labels[".Lca_rom_name_21X"], START + 125)
        self.assertEqual(labels[".Lca_rom_name_0R"], START + 948)
        self.assertEqual([(r["image_offset"], r["displacement"]) for r in rows if "displacement" in r],
                         [(11, -672954), (36, -672970), (62, 61), (68, -673011), (74, -313810),
                          (99, -673033), (118, 825), (123, 0), (137, -673080), (143, -148)])
        calls = first_calls(rows, self.pins)
        self.assertEqual([(c["cursor"], c["tag"], c["steps"], c["return_offset"]) for c in calls],
                         [(0, 1, 19, 148), (1, 0, 17, 79)])
        with self.assertRaisesRegex(ValueError, "wrong first reader calls"):
            first_calls(rows, b"\x00\x01")
        rows[13]["target_virtual_address"] = START
        with self.assertRaisesRegex(ValueError, "invalid reader prefix path"):
            first_calls(rows, self.pins)

    def test_rocq(self):
        source = ROCQ.read_text()
        check_rocq(source, IMAGE)
        self.assertIn("BytesAt m (romNamePC b) (map B romNameBytes)", source)
        self.assertIn("Definition afterAnonCall b := romNameOffset b 79.", source)
        self.assertIn("Definition afterParentCall b := romNameOffset b 148.", source)
        bounds = re.findall(r"^Lemma rom_name_op_\d+ b : RomNameEncoding b (\d+) (\d+) ", source, re.M)
        rows, _ = verify(IMAGE, self.lines, SYMBOLS, *self.fields[:2])
        self.assertEqual([(int(i), int(n)) for i, n in bounds],
                         [(r["image_offset"], r["next_image_offset"] - r["image_offset"]) for r in rows])
        with self.assertRaisesRegex(ValueError, "romNameBytes"):
            check_rocq(source, IMAGE[:-1])

    def test_mutations(self):
        for i in range(len(IMAGE)):
            changed = bytearray(IMAGE)
            changed[i] ^= 1
            with self.subTest(byte=i), self.assertRaises(ValueError):
                verify(changed, self.lines, SYMBOLS, *self.fields[:2])
        for i in range(len(self.lines)):
            changed = self.lines.copy()
            changed[i] += "x"
            with self.subTest(line=i), self.assertRaises(ValueError):
                verify(IMAGE, changed, SYMBOLS, *self.fields[:2])
        for name, value in SYMBOLS.items():
            with self.subTest(symbol=name), self.assertRaises(ValueError):
                verify(IMAGE, self.lines, {**SYMBOLS, name: value + 1}, *self.fields[:2])

    def test_relocations(self):
        for start, end in [(START, END + len(AFTER_PARENT)), (EPILOGUE, WRAPPER)]:
            check_relocation(start - 8)
            check_relocation(end)
            for pos in range(start - 7, end):
                with self.subTest(address=pos), self.assertRaises(ValueError):
                    check_relocation(pos)

    @unittest.skipUnless(ELF, "set X64_CHECKER_ELF to verify the pinned ELF")
    def test_elf(self):
        report = check(Path(ELF), ASSEMBLY)
        self.assertEqual(report["image_hex"], IMAGE.hex())
        self.assertEqual(report["instructions"][16]["target_virtual_address"], ANON)
        self.assertEqual(report["instructions"][-1]["target_virtual_address"], START)
        self.assertEqual(report["pin_rom_disp"], 21507)
        self.assertEqual(report["dynamic_relocations_inspected"], 35)
        self.assertFalse(report["proof_acceptance"])
        self.assertFalse(report["full_port_complete"])
