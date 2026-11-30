#!/usr/bin/env python3
"""Derive source inductive parsing from an actual accepted nonzero scanner call at any fuel."""
import argparse
from pathlib import Path
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFuel ScanTypes ScanCursorResult ScanCursorIndDecl
 AguaLFrontInputList AguaLFrontSourceSubEnd AguaLFrontInductiveScanResult AguaCheckerSourceProgram
 AguaCheckerFrontDeclNested AguaCheckerFrontDeclNestedSource.
Import ListNotations X64Words AguaL AguaLFuel ScanTypes ScanCursorResult AguaLFrontInputList AguaLFrontSourceSubEnd AguaLFrontInductiveScanResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_inductive_scan_result fuel s index returned final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"scan_ind_decl"[index]s=Ok(returned,final)->
 final=s/\returned=[W(Z.of_nat(readerEnd(ScanCursorIndDecl.scanIndDecl(frontInput(heap s))(Z.to_nat(U index)))))] .
Proof.
 intros Size Run;set(enough:=Nat.max fuel(checkerIndBudget(heap s))).
 assert(More:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram enough)"scan_ind_decl"[index]s=Ok(returned,final)).
 { eapply invoke_extends;[|exact Run];intros code state result Accepted.
   eapply exec_success_more;[unfold enough;apply Nat.le_max_l|exact Accepted]. }
 rewrite(checker_ind_source_uniform enough s index Size ltac:(unfold enough;apply Nat.le_max_r))in More.
 injection More as Values Final;split;congruence.
Qed.
Theorem checker_inductive_scan_accepted fuel s index endpoint final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->endpoint<>W 0->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"scan_ind_decl"[index]s=Ok([endpoint],final)->
 final=s/\exists types ctors recs ending,
 ScanCursorIndDecl.scanIndDecl(frontInput(heap s))(Z.to_nat(U index))=Success(DRInd types ctors recs)ending/\
 endpoint=W(Z.of_nat ending).
Proof.
 intros Size Nonzero Run;destruct(checker_inductive_scan_result fuel s index[endpoint]final Size Run)as[Final Values].
 split;[exact Final|].
 destruct(ScanCursorIndDecl.scanIndDecl(frontInput(heap s))(Z.to_nat(U index)))as[record ending|tag position]eqn:Parsed.
 - destruct(scan_inductive_result _ _ _ _ Parsed)as[types[ctors[recs Same]]];subst record.
   exists types,ctors,recs,ending;split;[reflexivity|cbn[readerEnd]in Values;congruence].
 - cbn[readerEnd]in Values;change([endpoint]=[W 0])in Values;exfalso;apply Nonzero;now injection Values.
Qed.
Print Assumptions checker_inductive_scan_accepted.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveScanAccepted.v').write_text(TEXT)
 print('Generated original accepted scanner to complete source inductive parse at arbitrary successful fuel.')
if __name__=='__main__':main()
