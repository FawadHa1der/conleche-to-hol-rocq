#!/usr/bin/env python3
"""Bind the complete original expected-K computation to source metadata."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA
from level_leq_zero_checker import LOOKUPS
TEXT = r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax ScanTypes ExportC X64Words AguaL AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaExprObservation AguaLTemporaryLevelMemory
 AguaLFrontInductiveKCode AguaLFrontInductiveKInputs AguaLFrontInductiveK AguaLFrontInductiveRecCheckCode
 AguaLFrontInductiveTypeVector AguaLFrontInductiveExprVector AguaLFrontInductiveCtorVector AguaLFrontInductiveOrderResult AguaLFrontInductiveOrderMemory
 AguaCheckerSourceProgram AguaCheckerExprView AguaCheckerInductivePiResult AguaCheckerLevelEquivZero AguaCheckerTemporaryLevelNode
 AguaCheckerLevelCombine AguaCheckerLevelSimplify AguaCheckerLevelSubst AguaCheckerLevelDistribution AguaCheckerLevelCases AguaCheckerLevelIMax AguaCheckerLevelLeqZero AguaCheckerLevelEqualZero @PARTS@.
Import ListNotations ScanTypes X64Words AguaL AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaExprObservation AguaLTemporaryLevelMemory
 AguaLFrontInductiveKCode AguaLFrontInductiveKInputs AguaLFrontInductiveK AguaLFrontInductiveRecCheckCode
 AguaLFrontInductiveTypeVector AguaLFrontInductiveExprVector AguaLFrontInductiveCtorVector AguaLFrontInductiveOrderResult AguaLFrontInductiveOrderMemory.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_k_definition:AguaCheckerSourceFn@K@=exactViK.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_k_lookup:lookup AguaCheckerSourceProgram "vi_k_expected"=Some exactViK.
Proof. rewrite <-checker_inductive_k_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram invoke exec.
Theorem checker_inductive_k_inputs fuel names levels graph s typeBase count exprBase output budget tys listed ctors returned final:
 NameLevelState names levels(heap s)->nameScratchOpen names=false->ExprObserved graph(heap s)->
 KInputs levels(heap s)typeBase count exprBase output tys listed ctors->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"vi_k_expected"[typeBase;count;exprBase;output;budget]s=Ok(returned,final)->
 locals final=locals s/\TemporaryLevelFrame(heap s)(heap final)/\NameLevelState names levels(heap final)/\returned=[recKWord(ExportC.kExpected tys listed ctors)].
Proof.
 exact(expected_k AguaCheckerSourceProgram fuel names levels graph s typeBase count exprBase output budget tys listed ctors returned final
 @LOOKUPS@ checker_level_equal_lookup checker_level_equiv_lookup checker_expr_view_lookup checker_inductive_pi_result_lookup checker_inductive_k_lookup).
Qed.
Theorem checker_inductive_k_expected fuel names levels graph s typeBase exprBase output budget records tys listed ctorBase allCtors pointers ctors returned final:
 NameLevelState names levels(heap s)->nameScratchOpen names=false->ExprObserved graph(heap s)->
 TypeVector(heap s)typeBase records->ExprVector levels(heap s)exprBase tys->List.length tys=List.length records->
 Forall2(fun record values=>List.length(typeCtors record)=List.length values)records listed->
 CtorVector(heap s)ctorBase allCtors->Forall2(CtorPointer ctorBase allCtors)pointers ctors->OrderPrefix(heap s)output pointers->
 List.length pointers=List.length(List.concat listed)->Z.of_nat(List.length records)<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"vi_k_expected"[typeBase;W(Z.of_nat(List.length records));exprBase;output;budget]s=Ok(returned,final)->
 locals final=locals s/\TemporaryLevelFrame(heap s)(heap final)/\NameLevelState names levels(heap final)/\returned=[recKWord(ExportC.kExpected tys listed ctors)].
Proof.
 intros State Closed Observed Types Exprs Length Listed Ctors Pointers Prefix Count Bound Run.
 exact(checker_inductive_k_inputs fuel names levels graph s typeBase(W(Z.of_nat(List.length records)))exprBase output budget tys listed ctors returned final State Closed Observed
 (expected_k_inputs levels(heap s)typeBase exprBase output records tys listed ctorBase allCtors pointers ctors Types Exprs Length Listed Ctors Pointers Prefix Count Bound)Run).
Qed.
Print Assumptions checker_inductive_k_expected.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='vi_k_expected')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@K@',f'{index:04d}').replace('@LOOKUPS@',LOOKUPS)
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveK.v').write_text(text)
 print('Generated complete original expected-K metadata endpoints.')
if __name__=='__main__':main()
