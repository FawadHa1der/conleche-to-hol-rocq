(** Complete original nullary intern call refines its logical two-tier protocol. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaNullaryFind
  AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
  AguaLArenaNullaryInternInvoke AguaLArenaNullaryInternModel.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaNullaryFind
  AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
  AguaLArenaNullaryInternInvoke AguaLArenaNullaryInternModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNullaryInternCorrect.
Local Opaque U W.
Theorem nullary_intern_correct A D kind schema (key:A) p fuel name findName pushName growth s on persistent scratch values final dd :
  (forall a,a=key) -> SchemaWF schema -> recordWidth schema=W 1 -> NullaryShape schema ->
  NullaryStore A D kind schema (heap s) on persistent scratch ->
  lookup p findName=Some (exactNullaryFind (slotArray schema)) ->
  lookup p pushName=Some (exactNullaryPush (recordArray schema) (slotArray schema) (countAddress schema) growth) ->
  lookup p name=Some (exactNullaryIntern findName pushName) ->
  invoke p (exec p fuel) name [] s=Ok (values,final) ->
  locals final=locals s /\ exists value,values=[value] /\
    let '(h,persistent',scratch'):=nullaryInternModel A D kind schema key dd on persistent scratch in
    decode value=h /\ NullaryStore A D kind schema (heap final) on persistent' scratch'.
Proof.
  intros Unique WF Width Shape Rel FindLookup PushLookup Lookup Run.
  destruct (nullary_intern_invoke A D kind schema key p fuel name findName pushName growth s on persistent scratch values final dd
    Unique WF Width Rel FindLookup PushLookup Lookup Run) as [Locals [value [Values Outcome]]].
  split; [exact Locals|exists value; split; [exact Values|]].
  apply nullary_intern_model with (m:=heap s); assumption.
Qed.
Print Assumptions nullary_intern_correct.
End AguaLArenaNullaryInternCorrect.
