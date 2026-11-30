#!/usr/bin/env python3
"""Compose the real expected-K and following recursor validator calls."""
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
From ConLeche Require Import AguaLFrontInductiveKInputs AguaLFrontInductiveOrderListings AguaLFrontInductiveOrderMemory AguaLFrontInductiveOrderResult AguaLFrontInductiveCtorVector AguaLTemporaryLevelMemory AguaLTemporaryLevelInductiveVectors AguaCheckerFrontInductiveKRetained AguaCheckerFrontInductiveTailRecs.
Import AguaLFrontInductiveKInputs AguaLFrontInductiveOrderListings AguaLFrontInductiveOrderMemory AguaLFrontInductiveOrderResult AguaLFrontInductiveCtorVector AguaLTemporaryLevelMemory AguaLTemporaryLevelInductiveVectors AguaCheckerFrontInductiveKRetained AguaCheckerFrontInductiveTailRecs.
Theorem checker_inductive_tail_k names levels lists graph persistent scratch fuel s typeRecords ctorBase allCtors recRecords params
 typeNames types listed pointers ordered handles nameHandles levelHandles raw signal final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->nameScratchOpen names=false->
 TypeVector(heap s)(locals s 0)typeRecords->CtorVector(heap s)ctorBase allCtors->RecVector(heap s)(locals s 4)recRecords->Forall RecLimits recRecords->
 NameVector(heap s)(locals s 7)typeNames->ExprVector levels(heap s)(locals s 8)types->
 List.length typeNames=List.length types->List.length typeNames=List.length typeRecords->
 Forall2(fun record values=>List.length(typeCtors record)=List.length values)typeRecords listed->
 Forall2(CtorPointer ctorBase allCtors)pointers ordered->OrderPrefix(heap s)(locals s 12)pointers->
 List.length pointers=List.length(List.concat listed)->List.length ordered=List.length allCtors->
 Z.of_nat(List.length recRecords)<wordModulus->Z.of_nat(List.length typeRecords)<wordModulus->Z.of_nat(List.length allCtors)<wordModulus->Z.of_nat params<1000000000000000000->
 locals s 1=W(Z.of_nat(List.length typeRecords))->locals s 3=W(Z.of_nat(List.length allCtors))->locals s 5=W(Z.of_nat(List.length recRecords))->locals s 6=W(Z.of_nat params)->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)viTailAfterOrder s=Ok(signal,final)->
 TemporaryLevelFrame(heap s)(heap final)/\TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\signal=Returned[locals s 12]/\
 let selected:=if existsb nestedType typeRecords then []else recRecords in
 ExportC.mapM(ExportC.validateRec(ExportC.stateLk raw)params(List.length typeRecords)(List.length ordered)(ExportC.kExpected types listed ordered)typeNames types)selected=inr(repeat tt(List.length selected)).
Proof.
 intros State Closed Types Ctors Recs Limits Names Exprs NameLength TypeLength Counts Pointers Prefix PointerCount OrderedCount RecBound TypeBound CtorBound ParamsBound TypeCount CtorCount RecCount Params Run.
 assert(ExprLength:List.length types=List.length typeRecords)by lia.
 assert(Args:evalArgs[Var 0;Var 1;Var 8;Var 12;Var 11]s=Ok[locals s 0;W(Z.of_nat(List.length typeRecords));locals s 8;locals s 12;locals s 11]).
 { cbn[evalArgs evalE bind];rewrite TypeCount;reflexivity. }
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[13%nat]"vi_k_expected"[Var 0;Var 1;Var 8;Var 12;Var 11]_ s
 [locals s 0;W(Z.of_nat(List.length typeRecords));locals s 8;locals s 12;locals s 11]signal final Args Run)
 as[values[after[Call Tail]]].
 destruct(checker_inductive_k_retained names levels lists graph persistent scratch fuel s(locals s 0)(locals s 8)(locals s 12)(locals s 11)typeRecords types listed ctorBase allCtors pointers ordered handles nameHandles levelHandles raw values after
 State Closed Types Exprs ExprLength Counts Ctors Pointers Prefix PointerCount TypeBound Call)as[Locals[After[Frame Values]]];subst values.
 pose proof(temporary_level_type_vector _ _ _ _ Frame Types)as TypesAfter.
 pose proof(temporary_level_rec_vector _ _ _ _ Frame Recs)as RecsAfter.
 pose proof(temporary_level_name_vector names levels lists graph persistent scratch(heap s)(heap after)handles nameHandles levelHandles raw(locals s 7)typeNames State Frame Names)as NamesAfter.
 pose proof(temporary_level_expression_vector names levels lists graph persistent scratch(heap s)(heap after)handles nameHandles levelHandles raw(locals s 8)types State Frame Exprs)as ExprsAfter.
 destruct after as[memory registers];cbn[heap locals]in Locals,After,Frame,TypesAfter,RecsAfter,NamesAfter,ExprsAfter;subst registers.
 destruct(checker_inductive_tail_recs names levels lists graph persistent scratch fuel(setLocs(AguaL.State memory(locals s))[13%nat][recKWord(ExportC.kExpected types listed ordered)])typeRecords recRecords params(List.length allCtors)(ExportC.kExpected types listed ordered)typeNames types handles nameHandles levelHandles raw signal final
 After Closed TypesAfter RecsAfter Limits NamesAfter ExprsAfter NameLength TypeLength RecBound TypeBound CtorBound ParamsBound TypeCount CtorCount RecCount Params eq_refl Tail)
 as[Heap[Signal Checked]].
 cbn[heap setLocs setLoc locals Nat.eqb hd tl]in Heap,Signal.
 split;[rewrite Heap;exact Frame|split;[rewrite Heap;exact After|split;[exact Signal|rewrite OrderedCount;exact Checked]]].
Qed.
Print Assumptions checker_inductive_tail_k.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveTailK.v').write_text(TEXT)
 print('Generated actual expected-K to recursor validation composition.')
if __name__=='__main__':main()
