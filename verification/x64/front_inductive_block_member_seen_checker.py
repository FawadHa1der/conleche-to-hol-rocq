#!/usr/bin/env python3
"""Bind every accepted strict source block field to original member execution and complete metadata preservation."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle ScanTypes ScanCursorResult ScanCursorObject ScanCursorObjectReaders
 ScanCursorNatList ScanCursorIndTypeList ScanCursorIndCtorList ScanCursorIndRecList ScanCursorIndDecl AguaLFrontInductiveWorkCode
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveNestedEnvironment AguaLFrontInductiveNestedRecord AguaLFrontInductiveBlockStored
 AguaLFrontInductiveBlockSourceStep AguaCheckerSourceProgram AguaCheckerFrontInductiveBlockSeenLists AguaCheckerFrontInductiveBlockIgnored.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle ScanTypes ScanCursorResult ScanCursorObject AguaLFrontInductiveWorkCode
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveNestedEnvironment AguaLFrontInductiveNestedRecord AguaLFrontInductiveBlockStored AguaLFrontInductiveBlockSourceStep.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_block_member_seen fuel s base position key start seen record slot next ending returned final:
 RecordOwned(heap s)base(W 6)->BlockSeen(heap s)base seen record->WorkReady(heap s)71->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->(position<start<=List.length(frontInput(heap s)))%nat->
 ScanCursorIndDecl.fields key=Some slot->read slot(frontInput(heap s))start record=Success next ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"
 [W 4;base;W(Z.of_nat position);W(Z.of_nat(keyCode key));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\NestedPreserved(heap s)(heap final)base(W 6)/\BlockSeen(heap final)base(Nat.lor seen(mask slot))next.
Proof.
 intros Owned Seen Lists Size Bounds Field Parsed Run;destruct record as[[cs rs]ts].
 destruct(block_source_key_cases key slot Field)as[Key|[Key|[Key|[Key|Key]]]];subst key;
 cbn[ScanCursorIndDecl.fields]in Field;injection Field as <-;cbn[read slotOf ScanCursorObjectReaders.slotDrop]in Parsed.
 - destruct(ScanCursorNatList.scanNatList(frontInput(heap s))start)as[values endpoint|tag error]eqn:Source;[|discriminate].
   cbn[mapResult]in Parsed;injection Parsed as <- <-.
   destruct(checker_inductive_block_all_ignored fuel s base(W(Z.of_nat position))start values endpoint returned final Size(proj2 Bounds)Source Run)as[Returned[Locals Heap]].
   split;[exact Returned|split;[exact Locals|split;rewrite Heap]].
   + apply nested_preserved_refl;assumption.
   + exact(checker_inductive_block_ignored_seen(heap s)base seen(cs,rs,ts)0(or_introl eq_refl)Seen).
 - destruct(ScanCursorIndCtorList.scanIndCtors(frontInput(heap s))start)as[values endpoint|tag error]eqn:Source;[|discriminate].
   cbn[mapResult]in Parsed;injection Parsed as <- <-.
   exact(checker_inductive_block_ctors_seen fuel s base(W(Z.of_nat position))start seen(cs,rs,ts)values endpoint returned final Size Owned Lists Seen Source Run).
 - destruct(ScanCursorResult.scanBool(frontInput(heap s))start)as[values endpoint|tag error]eqn:Source;[|discriminate].
   cbn[mapResult]in Parsed;injection Parsed as <- <-.
   destruct(checker_inductive_block_unsafe_ignored fuel s base(W(Z.of_nat position))start values endpoint returned final Size(proj2 Bounds)Source Run)as[Returned[Locals Heap]].
   split;[exact Returned|split;[exact Locals|split;rewrite Heap]].
   + apply nested_preserved_refl;assumption.
   + exact(checker_inductive_block_ignored_seen(heap s)base seen(cs,rs,ts)2(or_intror eq_refl)Seen).
 - destruct(ScanCursorIndRecList.scanIndRecs(frontInput(heap s))start)as[values endpoint|tag error]eqn:Source;[|discriminate].
   cbn[mapResult]in Parsed;injection Parsed as <- <-.
   exact(checker_inductive_block_recs_seen fuel s base(W(Z.of_nat position))start seen(cs,rs,ts)values endpoint returned final Size Owned Lists Seen Source Run).
 - destruct(ScanCursorIndTypeList.scanIndTypes(frontInput(heap s))start)as[values endpoint|tag error]eqn:Source;[|discriminate].
   cbn[mapResult]in Parsed;injection Parsed as <- <-.
   exact(checker_inductive_block_types_seen fuel s base(W(Z.of_nat position))start seen(cs,rs,ts)values endpoint returned final Size Owned Lists Seen Source Run).
Qed.
Print Assumptions checker_inductive_block_member_seen.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontInductiveBlockMemberSeen.v').write_text(TEXT)
    print('Generated exhaustive original block member refinement to strict source field slots and full metadata.')

if __name__=='__main__':main()
