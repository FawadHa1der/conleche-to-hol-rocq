#!/usr/bin/env python3
"""Compose all three original nested block fields with complete typed seen-state retention."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInputList AguaLFrontKeyOracle ScanTypes ScanCursorResult
 ScanCursorIndTypeList ScanCursorIndCtorList ScanCursorIndRecList AguaLFrontInductiveWorkCode AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveNestedEnvironment AguaLFrontInductiveBlockStored AguaLFrontInductiveBlockSeenLists
 AguaCheckerSourceProgram AguaCheckerFrontInductiveBlockTypesOwned AguaCheckerFrontInductiveBlockCtorsOwned AguaCheckerFrontInductiveBlockRecsOwned.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInputList AguaLFrontKeyOracle ScanTypes ScanCursorResult
 AguaLFrontInductiveWorkCode AguaLFrontInductiveRecordOwnership AguaLFrontInductiveNestedEnvironment
 AguaLFrontInductiveBlockStored AguaLFrontInductiveBlockSeenLists.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_block_types_seen fuel s base position start seen record values ending returned final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->RecordOwned(heap s)base(W 6)->WorkReady(heap s)71->
 BlockSeen(heap s)base seen record->ScanCursorIndTypeList.scanIndTypes(frontInput(heap s))start=Success values ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"
 [W 4;base;position;W(Z.of_nat(keyCode kTypes));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\NestedPreserved(heap s)(heap final)base(W 6)/\
 BlockSeen(heap final)base(Nat.lor seen 16)(blockSetTypes record values).
Proof.
 intros Size Owned Lists Seen Parsed Run.
 destruct(checker_inductive_block_types_owned fuel s base position start returned final values ending Size Owned Lists Parsed Run)
 as[Returned[Locals[vector[Fresh[Bound[Separate[Span[Vector[Pointer[Count[Preserved[Header Other]]]]]]]]]]]].
 split;[exact Returned|split;[exact Locals|split;[exact Preserved|]]].
 apply(block_seen_types(heap s)(heap final)base seen record values Seen Preserved);[|exact Other].
 exists vector;split;[exact Pointer|split;[exact Count|split;[exact Vector|split;[exact Bound|split;assumption]]]].
Qed.
Print Assumptions checker_inductive_block_types_seen.
Theorem checker_inductive_block_ctors_seen fuel s base position start seen record values ending returned final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->RecordOwned(heap s)base(W 6)->WorkReady(heap s)71->
 BlockSeen(heap s)base seen record->ScanCursorIndCtorList.scanIndCtors(frontInput(heap s))start=Success values ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"
 [W 4;base;position;W(Z.of_nat(keyCode kCtors));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\NestedPreserved(heap s)(heap final)base(W 6)/\
 BlockSeen(heap final)base(Nat.lor seen 2)(blockSetCtors record values).
Proof.
 intros Size Owned Lists Seen Parsed Run.
 destruct(checker_inductive_block_ctors_owned fuel s base position start returned final values ending Size Owned Lists Parsed Run)
 as[Returned[Locals[vector[Fresh[Bound[Separate[Span[Vector[Pointer[Count[Preserved[Header Other]]]]]]]]]]]].
 split;[exact Returned|split;[exact Locals|split;[exact Preserved|]]].
 apply(block_seen_ctors(heap s)(heap final)base seen record values Seen Preserved);[|exact Other].
 exists vector;split;[exact Pointer|split;[exact Count|split;[exact Vector|split;[exact Bound|split;assumption]]]].
Qed.
Print Assumptions checker_inductive_block_ctors_seen.
Theorem checker_inductive_block_recs_seen fuel s base position start seen record values ending returned final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->RecordOwned(heap s)base(W 6)->WorkReady(heap s)71->
 BlockSeen(heap s)base seen record->ScanCursorIndRecList.scanIndRecs(frontInput(heap s))start=Success values ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"
 [W 4;base;position;W(Z.of_nat(keyCode kRecs));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\NestedPreserved(heap s)(heap final)base(W 6)/\
 BlockSeen(heap final)base(Nat.lor seen 8)(blockSetRecs record values).
Proof.
 intros Size Owned Lists Seen Parsed Run.
 destruct(checker_inductive_block_recs_owned fuel s base position start returned final values ending Size Owned Lists Parsed Run)
 as[Returned[Locals[vector[Fresh[Bound[Separate[Span[Vector[Pointer[Count[Preserved[Header Other]]]]]]]]]]]].
 split;[exact Returned|split;[exact Locals|split;[exact Preserved|]]].
 apply(block_seen_recs(heap s)(heap final)base seen record values Seen Preserved);[|exact Other].
 exists vector;split;[exact Pointer|split;[exact Count|split;[exact Vector|split;[exact Bound|split;assumption]]]].
Qed.
Print Assumptions checker_inductive_block_recs_seen.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontInductiveBlockSeenLists.v').write_text(TEXT)
    print('Generated actual three-list block seen-state updates with complete prior-field retention.')

if __name__=='__main__':main()
