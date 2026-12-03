#!/usr/bin/env python3
"""Fail-closed parser regressions; these do not execute or accept HOL proofs."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from bootstrap_hol import PASS, validate_log

CORE = "[NATIVE HOL CORE AUDIT PASS] exactly_three_source_axioms=true closed_definitions=112 closed_rewrites=34 closed_reflexivity_rewrite=true"


def fixture():
    rows = [CORE]
    for kind, count in (("AXIOM", 3), ("DEFINITION", 112), ("REWRITE", 34), ("PROOF", 1)):
        rows += [f"CLOUD_HOL_TERM\t{kind}\t{i}\t0\t0\t43" for i in range(count)]
    return "\n".join(rows + ["CLOUD_HOL_TYPE\t0\t626f6f6c\t0", "CLOUD_HOL_CONSTANT\t0\t54\t43", PASS])


class BootstrapLogTests(unittest.TestCase):
    def test_complete_parser_fixture(self):
        ledger = validate_log(fixture())
        self.assertEqual(len(ledger["terms"]["DEFINITION"]), 112)
        self.assertEqual(len(ledger["terms"]["PROOF"]), 1)

    def test_missing_or_duplicate_markers(self):
        for marker in (CORE, PASS):
            for text in (fixture().replace(marker, ""), fixture().replace(marker, marker + "\n" + marker)):
                with self.subTest(marker=marker, text=text[-120:]), self.assertRaises(ValueError):
                    validate_log(text)

    def test_unordered_markers_and_trailing_output(self):
        for text in (fixture().replace(CORE, PASS).removesuffix(PASS) + CORE,
                     fixture() + "\nafter exit marker"):
            with self.subTest(text=text[-120:]), self.assertRaises(ValueError):
                validate_log(text)

    def test_hypotheses_rejected(self):
        for text in (fixture().replace("AXIOM\t0\t0", "AXIOM\t0\t1"),
                     fixture().replace(PASS, "CLOUD_HOL_HYP\tAXIOM\t0\t0\t43\n" + PASS)):
            with self.assertRaises(ValueError):
                validate_log(text)

    def test_bad_term_encoding_rejected(self):
        for encoded in ("zz", "a", "", "ff"):
            with self.subTest(encoded=encoded), self.assertRaises((ValueError, UnicodeError)):
                validate_log(fixture().replace("PROOF\t0\t0\t0\t43", "PROOF\t0\t0\t0\t" + encoded))

    def test_missing_duplicate_or_misindexed_theorems(self):
        row = "CLOUD_HOL_TERM\tDEFINITION\t111\t0\t0\t43"
        for replacement in ("", row + "\n" + row, row.replace("111", "112")):
            with self.assertRaises(ValueError):
                validate_log(fixture().replace(row, replacement))

    def test_exception_markers_rejected(self):
        for marker in ("Fatal error:", "Error in included file", "Exception:"):
            with self.subTest(marker=marker), self.assertRaises(ValueError):
                validate_log(fixture().replace(PASS, marker + "\n" + PASS))

    def test_open_witness_rejected(self):
        with self.assertRaises(ValueError):
            validate_log(fixture().replace("PROOF\t0\t0\t0", "PROOF\t0\t0\t1"))

    def test_missing_or_bad_registries_rejected(self):
        row = "CLOUD_HOL_TYPE\t0\t626f6f6c\t0"
        for replacement in ("", row.replace("\t0\t", "\t1\t", 1)):
            with self.assertRaises(ValueError):
                validate_log(fixture().replace(row, replacement))


if __name__ == "__main__":
    unittest.main()
