#!/usr/bin/env python3
"""Retain reserved-name pins and closed scratch at the actual prepared entry."""
import argparse
import hashlib
from pathlib import Path

from grow_clear_checker import ROOT, SOURCE_SHA
from entry_prepared_source_checker import TEXT as ORIGINAL


def replace_once(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


TEXT = replace_once(
    ORIGINAL,
    'AguaCheckerEntryAfterFrontend AguaCheckerPrepareCompleteSource.',
    'AguaCheckerEntryAfterFrontend AguaCheckerPrepareCompletePins\n'
    ' AguaLRomNamesPins AguaCheckerReservedNameValues.')
TEXT = replace_once(
    TEXT,
    'AguaLFrontInputList AguaLFrontAllFileInput AguaLFrontAllFileRecord SourceHoistDecodedIndex.',
    'AguaLFrontInputList AguaLFrontAllFileInput AguaLFrontAllFileRecord SourceHoistDecodedIndex AguaLRomNamesPins.')
TEXT = TEXT.replace('checker_entry_prepared_source', 'checker_entry_prepared_pins')
TEXT = replace_once(
    TEXT,
    'ParamReady(heap prepared)/\\FullDeclarationArena levels(heap prepared)declarations/\\\n',
    'ParamReady(heap prepared)/\\FullDeclarationArena levels(heap prepared)declarations/\\\n'
    ' readWord(heap prepared)(tier0 1)(W 1)=W 0/\\\n'
    ' NamesPinned(heap prepared)(W 1)checkerReservedPrimaryNames/\\\n')
TEXT = replace_once(TEXT, 'destruct(checker_prepare_complete_source',
                    'destruct(checker_prepare_complete_pins')
TEXT = replace_once(
    TEXT,
    'as[PreparedValues[Locals[names\'[Views[PreparedState[PreparedParams PreparedArena]]]]]].',
    'as[PreparedValues[Locals[names\'[Views[PreparedState[PreparedParams[PreparedArena[PreparedFlag PreparedPins]]]]]]]].')
TEXT = replace_once(
    TEXT,
    'exact(conj PreparedState(conj PreparedParams(conj PreparedArena Tail))).',
    'exact(conj PreparedState(conj PreparedParams(conj PreparedArena(conj PreparedFlag(conj PreparedPins Tail))))).')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    assert hashlib.sha256((ROOT / 'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest() == SOURCE_SHA
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerEntryPreparedPins.v').write_text(TEXT)
    print('Generated actual entry preparation with retained pins and scratch closure; not compiled.')


if __name__ == '__main__':
    main()
