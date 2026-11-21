#!/usr/bin/env python3
"""Derive permanent recursor inputs directly from the actual object parser."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInputList ScanTypes ScanCursorResult ScanCursorIndRec
 AguaLFrontInductiveWorkCode AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRecStored AguaLFrontInductiveRecLimits
 AguaLFrontInductiveRecEnvironment AguaLFrontInductiveRuleVector AguaLFrontInductiveRecPermanentInputs
 AguaCheckerSourceProgram AguaCheckerFrontInductiveRecObjectLimits.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInputList ScanTypes ScanCursorResult
 AguaLFrontInductiveWorkCode AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRecStored AguaLFrontInductiveRecLimits
 AguaLFrontInductiveRecEnvironment AguaLFrontInductiveRuleVector AguaLFrontInductiveRecPermanentInputs.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_rec_object_inputs fuel s start base returned final record ending:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->RecordOwned(heap s)base(W 11)->WorkReady(heap s)71->
 ScanCursorIndRec.scanIndRec(frontInput(heap s))start=Success record ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_obj"[W(Z.of_nat start);W 2;base]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\RecStored(heap final)base record/\RecLimits record/\
 RecPreserved(heap s)(heap final)base/\
 U(recMinorWord(heap final)base)=Z.of_nat(recNumParams record+recNumMotives record+recNumMinors record)/\
 U(recMajorWord(heap final)base)=Z.of_nat(recNumParams record+recNumMotives record+recNumMinors record+recNumIndices record)/\
 RuleVector(heap final)(readWord(heap final)(tier0 70)(add base(W 9)))(recRules record)/\
 U(readWord(heap final)(tier0 70)(add base(W 10)))=Z.of_nat(List.length(recRules record)).
Proof.
 intros Size Owned Ready Parsed Run.
 destruct(checker_inductive_rec_object_limits fuel s start base returned final record ending Size Owned Ready Parsed Run)
 as[Returned[Locals[Stored[Limits Preserved]]]].
 destruct(rec_permanent_positions _ _ _ Stored Limits)as[Minor Major].
 destruct(rec_permanent_rules_input _ _ _ Stored Limits)as[Vector Count].
 split;[exact Returned|split;[exact Locals|split;[exact Stored|split;[exact Limits|split;[exact Preserved|split;[exact Minor|split;[exact Major|split;assumption]]]]]]].
Qed.
Print Assumptions checker_inductive_rec_object_inputs.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductiveRecObjectInputs.v').write_text(TEXT)
 print('Generated actual object parsing to exact nonwrapping recursor positions and nested rule count.')
if __name__=='__main__':main()
