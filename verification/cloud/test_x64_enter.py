"""Exercise the ca_enter inspection checks without executing or installing a checker."""
import unittest

from inspect_x64_enter import (
    AFTER, ENTER, IMAGE_SHA, OPS, ROCQ, SYMBOLS, check_relocation, sha,
    verify_instructions, verify_literals,
)

IMAGE = bytes.fromhex(
    "4c89bf00a80000 48899f08a80000 4c89a710a80000 4c89af18a80000"
    "55 4156 57 4889e5 4989ff 4989f6 498b27 498db700a80000"
    "4983ee01 7207 e85c3b0100"
)
LINES = [source for _, _, source in OPS]


class EnterInspection(unittest.TestCase):
    def test_exact_offsets_and_targets(self):
        self.assertEqual(sha(IMAGE), IMAGE_SHA)
        rows = verify_instructions(IMAGE, LINES, SYMBOLS)
        self.assertEqual([r["image_offset"] for r in rows],
                         [0, 7, 14, 21, 28, 29, 31, 32, 35, 38, 41, 44, 51, 55, 57])
        self.assertEqual([r["displacement"] for r in rows[-2:]], [7, 80732])
        self.assertEqual([r["target_virtual_address"] for r in rows[-2:]],
                         [0x1AE8D2, 0x1C242C])
        self.assertEqual(rows[-1]["next_image_offset"], 62)

    def test_every_octet_and_line_is_checked(self):
        for i in range(len(IMAGE)):
            altered = bytearray(IMAGE)
            altered[i] ^= 0x80
            with self.subTest(byte=i), self.assertRaises(ValueError):
                verify_instructions(altered, LINES, SYMBOLS)
        for i in range(len(LINES)):
            altered = LINES.copy()
            altered[i] = "nop"
            with self.subTest(line=i), self.assertRaises(ValueError):
                verify_instructions(IMAGE, altered, SYMBOLS)
        for altered in (IMAGE[:-1], IMAGE + b"\x00"):
            with self.assertRaises(ValueError):
                verify_instructions(altered, LINES, SYMBOLS)

    def test_linked_branch_destinations(self):
        for name in ("ca_exhausted", "ca_f_check"):
            moved = dict(SYMBOLS)
            moved[name] += 1
            with self.subTest(symbol=name), self.assertRaises(ValueError):
                verify_instructions(IMAGE, LINES, moved)

    def test_relocation_overlap_includes_partial_word(self):
        for pos in (ENTER - 8, AFTER):
            check_relocation(pos)
        for pos in (ENTER - 7, ENTER, ENTER + 51, AFTER - 1):
            with self.subTest(position=pos), self.assertRaises(ValueError):
                check_relocation(pos)

    def test_rocq_bytes_pointer_and_order(self):
        files = ("X64SetupTailBytes.v", "X64EnterPrologueBytes.v", "X64CheckerCallBytes.v")
        sources = [(ROCQ / name).read_text(encoding="utf-8") for name in files]
        verify_literals(IMAGE, *sources)
        for index, old, new in ((0, "1763474", "1763475"), (1, "76;137;191", "76;137;190"),
                                (2, "B 232", "B 233"), (2, "1763538", "1763539"),
                                (2, "subBytes ++ belowBytes", "belowBytes ++ subBytes")):
            altered = sources.copy()
            self.assertIn(old, altered[index])
            altered[index] = altered[index].replace(old, new)
            with self.subTest(change=new), self.assertRaises(ValueError):
                verify_literals(IMAGE, *altered)


if __name__ == "__main__":
    unittest.main()
