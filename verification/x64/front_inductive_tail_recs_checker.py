#!/usr/bin/env python3
"""Compose the actual tail's final recursor call with exact source checks."""
import argparse
from pathlib import Path
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC X64Words X64CompilerBin AguaL AguaLStage AguaLFirstCallAccepted
 AguaLArenaNameGraph AguaLFrontTenSourceState AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveExprVector
 AguaLFrontInductiveTypeVector AguaLFrontInductiveRecVector AguaLFrontInductiveRecLimits AguaLFrontInductiveRecCheckCode
 AguaLFrontInductiveRecTraversalCode AguaLFrontInductiveNestedSource AguaCheckerSourceProgram
 AguaCheckerInductiveNested AguaCheckerFrontInductiveRecsGo AguaCheckerFrontInductiveRecs AguaLFrontInductiveTailCode AguaLRuntimeSelectedReturn.
Import ListNotations ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLFirstCallAccepted
 AguaLArenaNameGraph AguaLFrontTenSourceState AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveExprVector
 AguaLFrontInductiveTypeVector AguaLFrontInductiveRecVector AguaLFrontInductiveRecLimits AguaLFrontInductiveRecCheckCode
 AguaLFrontInductiveRecTraversalCode AguaLFrontInductiveNestedSource.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLFrontInductiveTailCode AguaLRuntimeSelectedReturn.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_inductive_tail_recs names levels lists graph persistent scratch fuel s typeRecords recRecords params nCtors expected typeNames types handles nameHandles levelHandles raw signal final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->nameScratchOpen names=false->
 TypeVector(heap s)(locals s 0)typeRecords->RecVector(heap s)(locals s 4)recRecords->Forall RecLimits recRecords->
 NameVector(heap s)(locals s 7)typeNames->ExprVector levels(heap s)(locals s 8)types->
 List.length typeNames=List.length types->List.length typeNames=List.length typeRecords->
 Z.of_nat(List.length recRecords)<wordModulus->Z.of_nat(List.length typeRecords)<wordModulus->Z.of_nat nCtors<wordModulus->Z.of_nat params<1000000000000000000->
 locals s 1=W(Z.of_nat(List.length typeRecords))->locals s 3=W(Z.of_nat nCtors)->locals s 5=W(Z.of_nat(List.length recRecords))->locals s 6=W(Z.of_nat params)->locals s 13=recKWord expected->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)viTailAfterK s=Ok(signal,final)->
 heap final=heap s/\signal=Returned[locals s 12]/\
 let selected:=if existsb nestedType typeRecords then []else recRecords in
 ExportC.mapM(ExportC.validateRec(ExportC.stateLk raw)params(List.length typeRecords)nCtors expected typeNames types)selected=inr(repeat tt(List.length selected)).
Proof.
 intros State Closed Types Recs Limits Names Exprs NameLength TypeLength RecBound TypeBound CtorBound ParamsBound TypeCount CtorCount RecCount Params Expected Run.
 assert(Args:evalArgs[Var 0;Var 1;Var 4;Var 5;Var 6;Var 3;Var 13;Var 7;Var 8;Var 11]s=
 Ok(recsArgs(locals s 0)(List.length typeRecords)(locals s 4)(List.length recRecords)params nCtors expected(locals s 7)(locals s 8)(locals s 11))).
 { cbn[evalArgs evalE bind recsArgs];rewrite TypeCount,CtorCount,RecCount,Params,Expected;reflexivity. }
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[14%nat]"vi_recs"[Var 0;Var 1;Var 4;Var 5;Var 6;Var 3;Var 13;Var 7;Var 8;Var 11]_ s
 (recsArgs(locals s 0)(List.length typeRecords)(locals s 4)(List.length recRecords)params nCtors expected(locals s 7)(locals s 8)(locals s 11))signal final Args Run)
 as[values[after[Call Tail]]].
 destruct(checker_inductive_recs_source names levels lists graph persistent scratch fuel s(locals s 0)typeRecords(locals s 4)recRecords params nCtors expected(locals s 7)(locals s 8)(locals s 11)typeNames types handles nameHandles levelHandles raw values after
 State Closed Types Recs Limits Names Exprs NameLength TypeLength RecBound TypeBound CtorBound ParamsBound Call)as[After[Values Checked]];subst after values.
 cbn[step evalArgs evalE bind setLocs setLoc heap locals Nat.eqb hd tl]in Tail.
 injection Tail as Signal Final;subst signal final;split;[reflexivity|split;[reflexivity|exact Checked]].
Qed.
Print Assumptions checker_inductive_tail_recs.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveTailRecs.v').write_text(TEXT)
 print('Generated actual validator tail recursor call composition.')
if __name__=='__main__':main()
