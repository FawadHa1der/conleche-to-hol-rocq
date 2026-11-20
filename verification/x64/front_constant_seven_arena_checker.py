#!/usr/bin/env python3
"""Enhance actual constant semantics with preservation of all seven earlier stores."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''(** Actual const interning: original source footprint and full hash-cons
    model together establish the physical constant node and graph extension. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLExtraProtectedWrites AguaLArenaExtraProtectedMemory AguaLArenaExtraConstructorFrame
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaGrowHash AguaLArenaColumnPackedRelation AguaLArenaConstModelSevenStores
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension
 AguaCheckerFrontConstantArena AguaLFrontTripleExprStores AguaLFrontConstantSevenStores AguaCheckerSourceProgram AguaCheckerConstIntern AguaCheckerConstColumnPush AguaCheckerKeyedFind.
Import ListNotations X64Words AguaL AguaLExtraProtectedWrites AguaLArenaExtraProtectedMemory AguaLArenaExtraConstructorFrame
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaGrowHash AguaLArenaColumnPackedRelation AguaLArenaConstModelSevenStores
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension.
Import AguaLFrontTripleExprStores AguaLFrontConstantSevenStores.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_intern_const_seven_stores graph fuel s a b values final:
 TripleExprStores graph(heap s)->ExprObserved graph(heap s)->
 PackedColumnStore word ExprKind(constructorSchema CConst)60(W 0)(fun x=>x)fnvPair(heap s)(exprScratchOpen graph)
 (constRows(persistentExprs graph))(constRows(scratchExprs graph))->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_const"[a;b]s=Ok(values,final)->
 (U(hd(W 0)values)<hmodulus)%Z->
 ExtraConstructorFrame CConst 60(heap s)(heap final) /\locals final=locals s /\
 exists graph' value,values=[value] /\TripleExprStores graph'(heap final) /\ExprObserved graph'(heap final) /\
 PackedColumnStore word ExprKind(constructorSchema CConst)60(W 0)(fun x=>x)fnvPair(heap final)(exprScratchOpen graph')
 (constRows(persistentExprs graph'))(constRows(scratchExprs graph')) /\
 ExprViewsExtend graph graph' /\physicalExprView(heap final)value=Some(NodeConst a b).
Proof.
 intros Stores Observed Store Run Fit;pose proof(checker_intern_const_constructor_frame fuel s a b values final Run)as Frame.
 destruct(checker_intern_const_table_correct fuel s a b values final(exprScratchOpen graph)
 (constRows(persistentExprs graph))(constRows(scratchExprs graph))Store Run)as[A[B[Locals[value[Values Post]]]]].
 rewrite Values in Fit;cbn[hd]in Fit.
 destruct(const_model_seven_stores graph(heap s)(heap final)a b _ value Stores Observed Frame Fit Post)
 as(graph' & Stores' & Observed' & Store' & Extend & View).
 split;[exact Frame|split;[exact Locals|exists graph',value;exact(conj Values(conj Stores'(conj Observed'(conj Store'(conj Extend View)))))]].
Qed.
Print Assumptions checker_intern_const_seven_stores.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontConstantSevenArena.v').write_text(TEXT)
 print('Generated AguaCheckerFrontConstantSevenArena.v.')
if __name__=='__main__':main()
