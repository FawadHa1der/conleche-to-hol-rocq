#!/usr/bin/env python3
"""Retain physical reserved pins and scratch closure at complete preparation."""
import argparse
from pathlib import Path
from prepare_complete_source_checker import TEXT


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    header, statement = TEXT.split('Theorem checker_prepare_complete_source', 1)
    statement = statement.split('\nProof.\n', 1)[0]
    ending = 'ParamReady(heap final)/\\FullDeclarationArena levels(heap final)(SourcePreparation.prepare prefix suffix).'
    assert statement.count(ending) == 1
    statement = statement.replace(ending, ending[:-1] + '/\\\n readWord(heap final)(tier0 1)(W 1)=W 0/\\NamesPinned(heap final)(W 1)checkerReservedPrimaryNames.')
    text = header + '''From ConLeche Require Import AguaLRomNamesReadFrame AguaCheckerPrepareReservedFrame AguaCheckerPrepareCompleteSource.
Theorem checker_prepare_complete_pins''' + statement + '''
Proof.
 intros SourceState Params Arena Flag Prefix NameTable SeenTable SeenMean Pins Run.
 destruct(checker_prepare_complete_source names levels lists graph persistent scratch handles nameHandles levelHandles raw prefix suffix
  oldNameTable table seen fuel s values final SourceState Params Arena Flag Prefix NameTable SeenTable SeenMean Pins Run)
  as[Values[Locals[names'[Views[State[Ready Rows]]]]]].
 destruct(checker_prepare_reserved_frame fuel s values final Run)as[PinWords FlagRead].
 split;[exact Values|split;[exact Locals|]].
 exists names';split;[exact Views|split;[exact State|split;[exact Ready|split;[exact Rows|split]]]].
 - rewrite FlagRead;exact Flag.
 - exact(AguaLRomNamesReadFrame.ordered names names' levels levels(heap s)(heap final)(W 1)checkerReservedPrimaryNames
   (eight_shared _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ SourceState))
   (eight_shared _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ State))Views PinWords Pins).
Qed.
Print Assumptions checker_prepare_complete_pins.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerPrepareCompletePins.v').write_text(text)
    print('Generated retained-pin preparation wrapper; not compiled.')


if __name__ == '__main__':
    main()
