(** Full actual let/projection interning refines the exact finite two-tier
    model, restores caller locals and proves its concrete physical footprint. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordInternModel
 AguaLArenaProtectedObservations AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLArenaTripleFindCode AguaLArenaTriplePushCode
 AguaLArenaTripleInternCode AguaLArenaTripleInternOutcome AguaLArenaTripleInternBody AguaLArenaTripleInternModel AguaLArenaTripleInternProtected.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordInternModel
 AguaLArenaProtectedObservations AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLArenaTripleFindCode AguaLArenaTriplePushCode
 AguaLArenaTripleInternCode AguaLArenaTripleInternOutcome AguaLArenaTripleInternBody AguaLArenaTripleInternModel AguaLArenaTripleInternProtected.
Unset Implicit Arguments.
Module AguaLArenaTripleInternCorrect.
Local Opaque U W.
Theorem triple_intern_correct kind p fuel name findName pushName pb sb state a b c values final on persistent scratch dd:
 TripleFits kind a b c->WordBases(constructorSchema(tripleExprConstructor kind))pb sb->
 TripleStore kind(heap state)on persistent scratch->lookup p findName=Some(exactTripleFind kind)->
 lookup p pushName=Some(completeTriplePush kind)->lookup p name=Some(exactTripleIntern kind findName pushName pb sb)->
 invoke p(exec p fuel)name[a;b;c]state=Ok(values,final)->
 locals final=locals state /\ConstructorFrame(tripleExprConstructor kind)(heap state)(heap final) /\
 exists value,values=[value] /\let '(h,persistent',scratch'):=tripleInternModel kind(a,b,c)dd on persistent scratch in
 decode value=h /\TripleStore kind(heap final)on persistent' scratch'.
Proof.
 intros Fit Bases Store Find Push Lookup Run;apply invoke_body with(fd:=exactTripleIntern kind findName pushName pb sb)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(tripleInternBody kind findName pushName pb sb)(State(heap state)(localsInit[a;b;c]))=Ok(r,last))in Body.
 destruct(triple_intern_body kind p fuel findName pushName pb sb(State(heap state)(localsInit[a;b;c]))on persistent scratch r last dd
 Fit Store Find Push Body)as[value[Signal Outcome]].
 destruct(triple_intern_body_protected kind p fuel findName pushName pb sb(State(heap state)(localsInit[a;b;c]))on persistent scratch r last
 Fit Store Find Push Body)as[other[Other Frame]].
 subst r;cbn[retVal]in Values;subst final;split;[reflexivity|];split;[exact Frame|].
 exists value;split;[exact Values|];exact(triple_intern_model kind pb sb(a,b,c)dd(heap state)on persistent scratch value(heap last)Bases Store Outcome).
Qed.
End AguaLArenaTripleInternCorrect.
Print Assumptions AguaLArenaTripleInternCorrect.triple_intern_correct.
