#!/usr/bin/env python3
"""Run with: python3 -B test_rule_histories.py ORIGINALS_JSON CANDIDATE.

The tests use the review script in this directory, including when run outside
a checkout. No compiler, old source directory, writable storage or network
access is needed.
"""
import copy
import json
from pathlib import Path
import sys
import unittest
import importlib.util


SPEC = importlib.util.spec_from_file_location(
    'check_rule_histories', Path(__file__).with_name('check_rule_histories.py'))
c = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(c)


def check(receipt, merged):
    return c.reconstruct(receipt, merged)


class TestEquivalence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not hasattr(cls, "receipt"):
            root = next((p for p in Path(__file__).resolve().parents
                         if (p / "rocq" / (c.UNIT + ".v")).is_file()), None)
            if root is None:
                raise RuntimeError("Pass ORIGINALS_JSON and CANDIDATE when outside a checkout")
            cls.receipt = (root / "verification/cloud/evidence/agua-worker-rule-histories-v1"
                           / "originals.json").read_bytes()
            cls.merged = (root / "rocq" / (c.UNIT + ".v")).read_bytes()
        cls.observed = check(cls.receipt, cls.merged)
        cls.originals = {}
        for name in c.PINS:
            row = cls.observed["modules"][name]
            i, j = row["byte_range"]
            cls.originals[name] = (row["original_header"].encode() + cls.merged[i:j]
                                   + row["original_queries"].encode())

    def test_roundtrip(self):
        out = c.review(self.originals, self.merged)
        self.assertEqual(c.encode(out), self.receipt)
        self.assertEqual(len(out["modules"]), 7)
        self.assertEqual(out["original_queries"], 27)
        self.assertEqual(len(out["grouped_queries"]), 44)
        self.assertEqual([len(out[k]) for k in ["require_conleche", "require_stdlib"]], [49, 7])
        self.assertEqual({name: c.digest(blob) for name, blob in self.originals.items()}, c.PINS)

    def reject_source(self, blob):
        self.assertNotEqual(blob, self.merged)
        # Updating the candidate hash must not conceal a modified proof,
        # extra command, dependency change or missing assumption query.
        altered = {**self.observed, "candidate_sha256": c.digest(blob)}
        with self.assertRaises(ValueError):
            check(c.encode(altered), blob)
        with self.assertRaises(ValueError):
            c.review(self.originals, blob)

    def test_module_changes(self):
        for name in c.PINS:
            row = self.observed["modules"][name]
            i, j = row["byte_range"]
            with self.subTest(changed_proof=name):
                self.reject_source(self.merged[:i] + self.merged[i:j].replace(
                    b"Proof.", b"proof.", 1) + self.merged[j:])
            with self.subTest(hidden_module=name):
                self.reject_source(self.merged[:i] + b"(* " + self.merged[i:j]
                                   + b" *)" + self.merged[j:])
            modified = dict(self.originals)
            modified[name] += b" "
            with self.subTest(changed_input=name), self.assertRaises(ValueError):
                c.review(modified, self.merged)

    def test_other_changes(self):
        for old, new in [
            (b"Lemma limit m", b"Lemma limit n"),
            (b"Qed.", b"Admitted."),
            (b"AguaLEnvPromoteKeep", b"AguaLEnvPromoteElse"),
            (b"AguaLEnvPromoteKeep", b"AguaLEnvPromoteKeep AguaLPendingRuleHistoryWindow"),
            (b"Unset Implicit", b"Set Implicit"),
            (b"Open Scope Z_scope.", b"Open Scope Z_scope. Axiom forged : False."),
            (b"Print Assumptions", b"Print Assumptions Fake.absent. Print Assumptions"),
            (c.ROOT.encode(), b"Wrong."),
            (b"AguaLPendingRuleHistoryWindow.kept", b"AguaLPendingRuleHistoryWindow.missing"),
            (b"AguaLPendingRuleHistoryWindow.limit", b"AguaLPendingRuleHistoryWindow.kept"),
        ]:
            with self.subTest(token=old):
                self.reject_source(self.merged.replace(old, new, 1))
        self.reject_source(self.merged + b"Print Assumptions x.\n")
        alloc = self.observed["modules"][c.PREFIX + "Allocation"]
        window = self.observed["modules"][c.PREFIX + "Window"]
        i, j = window["byte_range"][1], alloc["byte_range"][0]
        self.reject_source(self.merged[:i] + self.merged[i:j].replace(
            b"AguaLPendingRuleHistoryWindow", b"AguaLPendingRuleHistoryTables") + self.merged[j:])

    def test_malformed_receipts(self):
        for blob in [b"[]", b"null", b"", self.receipt + b" ",
                     b'{"file": "ignored", ' + self.receipt[1:]]:
            with self.assertRaises(ValueError):
                check(blob, self.merged)
        for key in self.observed:
            altered = dict(self.observed)
            del altered[key]
            with self.subTest(missing_field=key), self.assertRaises(ValueError):
                check(c.encode(altered), self.merged)
        for field, value in [
            ("byte_range", [False, 4]), ("byte_range", [-1, 5]),
            ("byte_range", [0, len(self.merged) + 1]), ("byte_range", [10, 9]),
            ("original_header", " "), ("original_queries", " "),
            ("internal_imports", []), ("module_sha256", "0" * 64),
            ("sha256", "0" * 64), ("extra", 1)
        ]:
            altered = copy.deepcopy(self.observed)
            altered["modules"][c.PREFIX + "Batch"][field] = value
            with self.subTest(record=field), self.assertRaises(ValueError):
                check(c.encode(altered), self.merged)

    def test_proof_edits_with_matching_record_digests(self):
        # Derive all record digests directly from the modified source, then
        # require rejection using the immutable pins in the checker.
        forged = copy.deepcopy(self.observed)
        name = c.PREFIX + "Window"
        row = forged["modules"][name]
        i, j = row["byte_range"]
        blob = self.merged.replace(b"Lemma limit m", b"Lemma limit n", 1)
        self.assertNotEqual(blob, self.merged)
        row["module_sha256"] = c.digest(blob[i:j])
        row["sha256"] = c.digest(row["original_header"].encode() + blob[i:j]
                                 + row["original_queries"].encode())
        forged["candidate_sha256"] = c.digest(blob)
        with self.assertRaisesRegex(ValueError, "reconstructed original"):
            check(c.encode(forged), blob)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    TestEquivalence.receipt = Path(sys.argv[1]).read_bytes()
    TestEquivalence.merged = Path(sys.argv[2]).read_bytes()
    unittest.main(argv=sys.argv[:1])
