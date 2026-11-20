#!/usr/bin/env python3
"""Bind actual constant interning to physical expression graph preservation."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''(** Actual const interning: original source footprint and full hash-cons
    model together establish the physical constant node and graph extension. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLExtraProtectedWrites AguaLArenaExtraProtectedMemory AguaLArenaExtraConstructorFrame
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaGrowHash AguaLArenaColumnPackedRelation AguaLArenaConstModelObserved
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension
 AguaCheckerSourceProgram AguaCheckerConstIntern AguaCheckerConstColumnPush AguaCheckerKeyedFind.
Import ListNotations X64Words AguaL AguaLExtraProtectedWrites AguaLArenaExtraProtectedMemory AguaLArenaExtraConstructorFrame
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaGrowHash AguaLArenaColumnPackedRelation AguaLArenaConstModelObserved
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprBvarExtension.
Open Scope string_scope.
Unset Implicit Arguments.
Definition constantStorageCalls name:=String.eqb name "intern_const"||String.eqb name "const_push"||String.eqb name "const_find".
Theorem checker_constant_store_program:ExtraStoreProgram 18 19 60(W 18)constantStorageCalls AguaCheckerSourceProgram.
Proof.
 intros name fd Allowed Lookup;unfold constantStorageCalls in Allowed;rewrite !orb_true_iff in Allowed.
 destruct Allowed as[[Allowed|Allowed]|Allowed];apply String.eqb_eq in Allowed;subst name.
 - rewrite checker_intern_const_complete_lookup in Lookup;injection Lookup as <-;vm_compute;reflexivity.
 - rewrite checker_const_push_complete_lookup in Lookup;injection Lookup as <-;vm_compute;reflexivity.
 - rewrite checker_const_find_keyed_lookup in Lookup;injection Lookup as <-;vm_compute;reflexivity.
Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_constant_storage_frame fuel name args s values final:constantStorageCalls name=true->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args s=Ok(values,final)->
 ExtraStoreFrame 18 19 60(W 18)(heap s)(heap final).
Proof.
 apply call_extra_store_frame with(calls:=constantStorageCalls);
 [discriminate|discriminate|discriminate|exact checker_constant_store_program].
Qed.
Theorem checker_intern_const_constructor_frame fuel s a b values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_const"[a;b]s=Ok(values,final)->
 ExtraConstructorFrame CConst 60(heap s)(heap final).
Proof.
 intro Run;destruct(checker_constant_storage_frame fuel "intern_const"[a;b]s values final eq_refl Run)as[Arrays Controls Bytes Globals Sizes].
 constructor;[intros c E R S C;apply Arrays;assumption|exact Controls|apply Sizes].
Qed.
Theorem checker_intern_const_arena graph fuel s a b values final:
 ExprObserved graph(heap s)->
 PackedColumnStore word ExprKind(constructorSchema CConst)60(W 0)(fun x=>x)fnvPair(heap s)(exprScratchOpen graph)
 (constRows(persistentExprs graph))(constRows(scratchExprs graph))->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_const"[a;b]s=Ok(values,final)->
 (U(hd(W 0)values)<hmodulus)%Z->
 ExtraConstructorFrame CConst 60(heap s)(heap final) /\locals final=locals s /\
 exists graph' value,values=[value] /\ExprObserved graph'(heap final) /\
 PackedColumnStore word ExprKind(constructorSchema CConst)60(W 0)(fun x=>x)fnvPair(heap final)(exprScratchOpen graph')
 (constRows(persistentExprs graph'))(constRows(scratchExprs graph')) /\
 ExprViewsExtend graph graph' /\physicalExprView(heap final)value=Some(NodeConst a b).
Proof.
 intros Observed Store Run Fit;pose proof(checker_intern_const_constructor_frame fuel s a b values final Run)as Frame.
 destruct(checker_intern_const_table_correct fuel s a b values final(exprScratchOpen graph)
 (constRows(persistentExprs graph))(constRows(scratchExprs graph))Store Run)as[A[B[Locals[value[Values Post]]]]].
 rewrite Values in Fit;cbn[hd]in Fit.
 destruct(const_model_observed graph(heap s)(heap final)a b _ value Observed Frame Fit Post)
 as[graph'[Observed'[Store'[Extend View]]]].
 split;[exact Frame|split;[exact Locals|exists graph',value;auto]].
Qed.
Print Assumptions checker_constant_store_program.
Print Assumptions checker_intern_const_arena.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontConstantArena.v').write_text(TEXT)
 print('Generated actual constant interner footprint and complete physical expression view.')
if __name__=='__main__':main()
