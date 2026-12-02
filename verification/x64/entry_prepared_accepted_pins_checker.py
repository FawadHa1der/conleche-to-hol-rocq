#!/usr/bin/env python3
"""Connect accepted raw input to prepared declarations with reserved-name pins."""
import argparse
import hashlib
from pathlib import Path

from grow_clear_checker import ROOT, SOURCE_SHA
from entry_prepared_pins_checker import TEXT as PREPARED

HEADER = PREPARED[:PREPARED.index('Theorem checker_entry_prepared_pins')]
TEXT = r'''
From ConLeche Require Import AguaCheckerEntryPreparedPins AguaCheckerEntryAcceptedInput.
Theorem checker_entry_prepared_accepted_pins input pins mode value fuel arguments values final:
 values<>[W 1]->Z.of_nat(List.length input)+4<wordModulus->
 run AguaCheckerSourceProgram fuel "check_a" arguments(setGlobal(initialHeap checkerTable input pins)mode value)=Ok(values,final)->
 exists records k signal last prepared names levels lists graph persistent scratch handles nameHandles levelHandles raw user declarations,
 AllFileInputLines(frontInput(initialHeap checkerTable input pins))0 records/\
 fuel=Datatypes.S k/\values=retVal signal/\final=heap last/\applyAllFileLines StateD_init records=inr user/\
 Related declarations(SourcePreparation.prepare(st_decls SourcePreludeParse.state)(st_decls user))/\
 TenSourceState names levels lists graph persistent scratch(heap prepared)handles nameHandles levelHandles raw/\
 ParamReady(heap prepared)/\FullDeclarationArena levels(heap prepared)declarations/\
 readWord(heap prepared)(tier0 1)(W 1)=W 0/\
 NamesPinned(heap prepared)(W 1)checkerReservedPrimaryNames/\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)checkerAfterPreparation(setLocs prepared[2%nat][W 0])=Ok(signal,last).
Proof.
 intros Accepted Size Run.
 destruct(checker_entry_accepted_input input pins mode value fuel arguments values final Accepted Size Run)as[records Parsed].
 destruct(checker_entry_prepared_pins input pins mode value records fuel arguments values final Accepted Size Parsed Run)
 as(k & signal & last & prepared & names & levels & lists & graph & persistent & scratch & handles & nameHandles & levelHandles & raw & user & declarations & Post).
 exists records,k,signal,last,prepared,names,levels,lists,graph,persistent,scratch,handles,nameHandles,levelHandles,raw,user,declarations.
 exact(conj Parsed Post).
Qed.
Print Assumptions checker_entry_prepared_accepted_pins.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    assert hashlib.sha256((ROOT / 'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest() == SOURCE_SHA
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerEntryPreparedAcceptedPins.v').write_text(HEADER + TEXT)
    print('Generated accepted raw input to prepared declarations and pins; not compiled.')


if __name__ == '__main__':
    main()
