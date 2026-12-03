#!/usr/bin/env python3
"""Dependency-plan regressions; never launch a compiler or proof kernel."""
from pathlib import Path
import tempfile
import unittest

from rocq_dependencies import ROOT, imports


class ImportTests(unittest.TestCase):
    def read(self, source):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'Source.v'
            path.write_text(source)
            return imports(path)

    def test_qualified_load_constructor(self):
        self.assertEqual(self.read('From ConLeche Require Import SourceLiveCommands.\n'
                                   'Check SourceLiveCommands.Load.\n'
                                   'Definition run := C.Load field index next.'),
                         ['SourceLiveCommands'])

    def test_actual_main_sources(self):
        # These five accepted sources triggered the previous false rejection.
        names = ['SourceLiveCoherentCalls', 'SourceLiveCommandHistory',
                 'SourceLiveCommandReport', 'SourceLiveMachine', 'SourceLiveProgramBounds']
        for name in names:
            with self.subTest(module=name):
                found = imports(ROOT / 'rocq' / (name + '.v'))
                self.assertIn('SourceLiveCommands', found)

    def test_actual_load_directives_are_rejected(self):
        for source in ['Load "external.v".', '  Load "external.v".',
                       'Check True. Load "external.v".',
                       'Check True.\nLoad Verbose "external.v".',
                       'Check C.Load.\nLoad "external.v".']:
            with self.subTest(source=source):
                with self.assertRaisesRegex(ValueError, 'unsupported dependency directive'):
                    self.read(source)

    def test_unsupported_requires_are_rejected(self):
        for source in ['Require Import External.', 'Require Export External.',
                       'Check C.Load. Require Import External.',
                       'From External Require Import Thing.',
                       'From Other.Library Require Export Thing.']:
            with self.subTest(source=source):
                with self.assertRaisesRegex(ValueError, 'unsupported dependency directive'):
                    self.read(source)

    def test_supported_imports_and_exports(self):
        self.assertEqual(self.read('From Stdlib Require Import Lists.List.\n'
                                   'From ConLeche Require Import A B.\n'
                                   'From ConLeche Require Export B C.'), ['A', 'B', 'C'])

    def test_comments_and_strings_are_not_directives(self):
        self.assertEqual(self.read('(* Load "external.v". (* Require Import Bad. *) *)\n'
                                   'Definition text := "Load ""external.v"". Require Bad.".\n'
                                   'From ConLeche Require Import A.'), ['A'])

    def test_qualified_local_import_remains_unsupported(self):
        with self.assertRaisesRegex(ValueError, 'qualified local module'):
            self.read('From ConLeche Require Import Nested.A.')

    def test_unterminated_lexical_context_fails_closed(self):
        for source in ['(* unfinished', 'Definition text := "unfinished']:
            with self.subTest(source=source):
                with self.assertRaisesRegex(ValueError, 'unterminated'):
                    self.read(source)


if __name__ == '__main__':
    unittest.main()
