#!/usr/bin/env python3
"""Derive the actual inductive declaration tag and cursor from the strict scanner."""
import argparse
from pathlib import Path
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLArenaHandleBitOps AguaLFrontKeyOracle
 AguaLFrontDeclRoutingCode AguaLFrontDeclMemberNatural ScanTypes ScanCursorResult ScanCursorIndDecl
 AguaLFrontSourceSubEnd AguaCheckerSourceProgram AguaCheckerFrontDeclRouting AguaCheckerFrontInductiveScanAccepted.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLArenaHandleBitOps AguaLFrontKeyOracle
 AguaLFrontDeclRoutingCode AguaLFrontDeclMemberNatural ScanTypes ScanCursorResult AguaLFrontSourceSubEnd.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W word byte eqb.
Theorem checker_inductive_decl_value fuel s position index types ctors recs ending tag n ps ty value hint height flags returned final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->Z.of_nat index<wordModulus->
 ScanCursorIndDecl.scanIndDecl(frontInput(heap s))index=Success(DRInd types ctors recs)ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"decl_val"
 [position;W 23;W(Z.of_nat index);tag;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 final=s/\returned=[W(Z.of_nat ending);W 25;W(Z.of_nat index);ps;ty;value;hint;height;flags].
Proof.
 intros Size Index Source Run;destruct fuel as[|fuel].
 { unfold invoke at 1 in Run;rewrite checker_decl_value_lookup in Run;cbn[exec bind]in Run;discriminate. }
 unfold invoke at 1 in Run;rewrite checker_decl_value_lookup in Run;
 cbn[exactDeclValue body exec declValueBody step evalC evalCmp evalE evalArgs bind locals localsInit nth]in Run;
 repeat progress(normalize_constants Run).
 match type of Run with
 |context[invoke ?program(exec ?program ?remaining)"scan_ind_decl" ?args ?ready]=>
  destruct(invoke program(exec program remaining)"scan_ind_decl"args ready)as[[scanned after]|error]eqn:Scan;
  cbn[bind]in Run;[|discriminate];
  destruct(checker_inductive_scan_result remaining ready(W(Z.of_nat index))scanned after ltac:(cbn[heap];lia)Scan)
  as[After Values];subst after
 end.
 cbn[heap]in Values;rewrite word_constant_value in Values by lia;rewrite Nat2Z.id,Source in Values.
 cbn[readerEnd]in Values;subst scanned;repeat progress(normalize_constants Run).
 destruct s;injection Run as Returned Final;subst;split;reflexivity.
Qed.
Print Assumptions checker_inductive_decl_value.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);args=p.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveDeclValue.v').write_text(TEXT)
 print('Generated actual strict inductive declaration value dispatch.')
if __name__=='__main__':main()
