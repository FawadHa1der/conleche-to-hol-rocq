#!/usr/bin/env python3
"""Regression coverage for the replay preflight's comment/string distinction."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

if __package__:
    from .check_rocq_tokens import LexicalError, forbidden_tokens
else:
    from check_rocq_tokens import LexicalError, forbidden_tokens


class RocqTokenTests(unittest.TestCase):
    def test_current_comment_false_positives(self):
        root = Path(__file__).resolve().parents[1]
        for name in ("SpecializedTelescopeReading", "SourceNodeHoleSubset",
                     "SourceConstructedHoleRelation"):
            with self.subTest(module=name):
                self.assertEqual(forbidden_tokens((root / "rocq" / (name + ".v")).read_text()), [])

    def test_nested_comments_and_quotes_inside_comments(self):
        text = '(* Parameter (* Axiom *) "*) Admitted (*" *)\nGoal True. exact I. Qed.'
        self.assertEqual(forbidden_tokens(text), [])

    def test_strings_doubled_quotes_and_comment_markers(self):
        text = 'Definition text := "Parameter ""Admitted"" (* Axiom *)".\nAxiom bad : False.'
        self.assertEqual(forbidden_tokens(text), [(2, "Axiom")])

    def test_every_forbidden_token_outside_comment(self):
        text = '(* Axiom hidden : False. *)\nAxiom bad : False.\nParameter x : nat.\nGoal False.\nAdmitted.'
        self.assertEqual(forbidden_tokens(text), [(2, "Axiom"), (3, "Parameter"), (5, "Admitted")])

    def test_comment_does_not_swallow_later_admission(self):
        self.assertEqual(forbidden_tokens('(* nested (* comment *) *) Admitted.'), [(1, "Admitted")])

    def test_identifier_substrings_are_not_commands(self):
        self.assertEqual(forbidden_tokens("Definition Axiom_count := 0. Definition Parameter' := 0."), [])

    def test_backslash_does_not_escape_rocq_quote(self):
        self.assertEqual(forbidden_tokens('Definition x := "\\". Admitted.'), [(1, "Admitted")])

    def test_malformed_lexical_input_fails_closed(self):
        for text in ('(* Admitted.', '"Axiom', '(* "*) Admitted.', '*) Admitted.'):
            with self.subTest(text=text), self.assertRaises(LexicalError):
                forbidden_tokens(text)

    def test_cli_returns_failure_for_real_admission_and_unreadable_input(self):
        script = Path(__file__).with_name("check_rocq_tokens.py")
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "Bad.v"
            source.write_text("Goal False. Admitted.\n")
            for path in (source, source.with_name("missing.v")):
                result = subprocess.run([sys.executable, str(script), str(path)], capture_output=True, text=True)
                self.assertEqual(result.returncode, 1)
                self.assertIn("ERROR:", result.stderr)


if __name__ == "__main__":
    unittest.main()
