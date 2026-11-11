(** Complete successful nullary push source execution. The actual growth body
    is retained and its branch is ruled out by the proved initial count. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSchema
  AguaLArenaSlots AguaLArenaRelation AguaLArenaAppend AguaLArenaNullaryGrowth
  AguaLArenaNullaryPushCode AguaLArenaNullaryPushHead AguaLArenaNullaryPushSlot
  AguaLArenaNullaryPushInsert AguaLArenaNullaryPushMemory.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSchema
  AguaLArenaSlots AguaLArenaRelation AguaLArenaAppend AguaLArenaNullaryGrowth
  AguaLArenaNullaryPushCode AguaLArenaNullaryPushHead AguaLArenaNullaryPushSlot
  AguaLArenaNullaryPushInsert AguaLArenaNullaryPushMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNullaryPushBody.
Local Opaque U W.
Theorem nullary_push_body p k schema growth s r final :
  SchemaWF schema -> recordWidth schema=W 1 ->
  TierLayout schema (heap s) (locals s 0) -> count schema (heap s) (locals s 0)=W 0 ->
  step p k (nullaryPushBody (recordArray schema) (slotArray schema) (countAddress schema) growth) s=Ok (r,final) ->
  r=Returned [W 0] /\
  heap final=appendRecord schema (heap s) (locals s 0) [W 0] (locals s 1) (W 0) (W 0).
Proof.
  intros WF Width Layout Empty Run; unfold nullaryPushBody in Run.
  destruct (nullary_push_head p k (recordArray schema) (slotArray schema) (countAddress schema) _ s r final Run)
    as [c [g [Count [Header [Cap [Room Writes]]]]]].
  assert (Zero:c=W 0).
  { unfold count,readWord,getD in Empty; rewrite Count in Empty; exact Empty. }
  subst c.
  destruct (nullary_push_insert p k (recordArray schema) (slotArray schema) (countAddress schema) _
    (pushHeadState s (W 0) g) r final Writes) as [offset [generation [Record [Offset [Generation Tail]]]]].
  assert (NoGrowth:(U (mul (add g (W 8)) (W 3)) <? U (mul (add (W 0) (W 1)) (W 4)))=false).
  { pose proof (nullary_no_growth schema (heap s) (locals s 0) (W 0) Layout eq_refl) as No.
    unfold slotCount,readWord,getD in No; rewrite Header in No; exact No. }
  cbn [step evalC evalCmp evalE evalBin evalArgs bind nullaryGrowCondition pushInsertState pushSlotState
    pushRecordState pushHeadState setLoc setHeap locals Nat.eqb] in Tail.
  rewrite NoGrowth in Tail; cbn [step evalArgs evalE bind] in Tail.
  injection Tail as Signal Output; subst r final; split; [reflexivity|].
  apply nullary_push_memory; assumption.
Qed.
Print Assumptions nullary_push_body.
End AguaLArenaNullaryPushBody.
