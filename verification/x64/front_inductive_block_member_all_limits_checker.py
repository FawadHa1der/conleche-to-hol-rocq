#!/usr/bin/env python3
"""Retain recursor limits through every original block member."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle ScanTypes ScanCursorResult ScanCursorObject ScanCursorObjectReaders
 ScanCursorNatList ScanCursorIndTypeList ScanCursorIndCtorList ScanCursorIndRecList ScanCursorIndDecl AguaLFrontInductiveWorkCode
 AguaLFrontInductiveBlockStored AguaLFrontInductiveBlockAllLimits AguaLFrontInductiveBlockSourceStep
 AguaCheckerSourceProgram AguaCheckerFrontInductiveBlockRecsLimits AguaCheckerFrontInductiveBlockTypesLimits AguaCheckerFrontInductiveBlockCtorsLimits.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle ScanTypes ScanCursorResult ScanCursorObject
 AguaLFrontInductiveWorkCode AguaLFrontInductiveBlockStored AguaLFrontInductiveBlockAllLimits AguaLFrontInductiveBlockSourceStep.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_block_member_all_limits fuel s base position key start record slot next ending returned final:
 WorkReady(heap s)70->WorkReady(heap s)71->BlockAllLimits record->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 ScanCursorIndDecl.fields key=Some slot->read slot(frontInput(heap s))start record=Success next ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"
 [W 4;base;W(Z.of_nat position);W(Z.of_nat(keyCode key));W(Z.of_nat start)]s=Ok(returned,final)->BlockAllLimits next.
Proof.
 intros Ready Lists Limits Size Field Parsed Run;destruct record as[[cs rs]ts];destruct Limits as[Ctors[Recs Types]].
 destruct(block_source_key_cases key slot Field)as[Key|[Key|[Key|[Key|Key]]]];subst key;
 cbn[ScanCursorIndDecl.fields]in Field;injection Field as <-;cbn[read slotOf ScanCursorObjectReaders.slotDrop]in Parsed.
 - destruct(ScanCursorNatList.scanNatList(frontInput(heap s))start)as[values endpoint|tag error]eqn:Source;[|discriminate].
   cbn[mapResult]in Parsed;injection Parsed as <- <-;repeat split;assumption.
 - destruct(ScanCursorIndCtorList.scanIndCtors(frontInput(heap s))start)as[values endpoint|tag error]eqn:Source;[|discriminate].
   cbn[mapResult]in Parsed;injection Parsed as <- <-;repeat split;try assumption.
   exact(checker_inductive_block_ctors_limits fuel s base(W(Z.of_nat position))start values endpoint returned final Size Ready Lists Source Run).
 - destruct(ScanCursorResult.scanBool(frontInput(heap s))start)as[values endpoint|tag error]eqn:Source;[|discriminate].
   cbn[mapResult]in Parsed;injection Parsed as <- <-;repeat split;assumption.
 - destruct(ScanCursorIndRecList.scanIndRecs(frontInput(heap s))start)as[values endpoint|tag error]eqn:Source;[|discriminate].
   cbn[mapResult]in Parsed;injection Parsed as <- <-;repeat split;try assumption.
   exact(checker_inductive_block_recs_limits fuel s base(W(Z.of_nat position))start values endpoint returned final Size Ready Lists Source Run).
 - destruct(ScanCursorIndTypeList.scanIndTypes(frontInput(heap s))start)as[values endpoint|tag error]eqn:Source;[|discriminate].
   cbn[mapResult]in Parsed;injection Parsed as <- <-;repeat split;try assumption.
   exact(checker_inductive_block_types_limits fuel s base(W(Z.of_nat position))start values endpoint returned final Size Ready Lists Source Run).
Qed.
Print Assumptions checker_inductive_block_member_all_limits.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductiveBlockMemberAllLimits.v').write_text(TEXT)
 print('Generated every original block field preserving recursor parser-origin limits.')
if __name__=='__main__':main()
