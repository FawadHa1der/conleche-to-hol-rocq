(** Actual interning push call statements, with their complete logical store posts. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaNullaryPushCode AguaLArenaNullaryPushLogical AguaLArenaNullaryInternCode.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaNullaryPushCode AguaLArenaNullaryPushLogical AguaLArenaNullaryInternCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNullaryInternPush.
Local Opaque U W.
Theorem nullary_push_call_persistent A D kind schema (key:A) p fuel name growth s persistent scratch d r final dd :
  (forall a,a=key) -> SchemaWF schema -> recordWidth schema=W 1 ->
  NullaryStore A D kind schema (heap s) false persistent scratch ->
  storeProbe schema (heap s) (W 0) (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;locals s 4;d] ->
  lookup p name=Some (exactNullaryPush (recordArray schema) (slotArray schema) (countAddress schema) growth) ->
  step p (exec p fuel) (nullaryPushCall name (W 0)) s=Ok (r,final) ->
  r=Normal /\ locals final 3=W 0 /\
  NullaryStore A D kind schema (heap final) false (push (fun _ _=>true) persistent key dd (decode (makeHandle schema (W 0) (W 0)))) scratch.
Proof.
  intros Unique WF Width Rel Probe Lookup; cbn [nullaryPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [W 0;locals s 4] s) as [[values mid]|err] eqn:Call;
    cbn [bind]; [|discriminate].
  destruct (nullary_push_persistent A D kind schema key p name fuel growth s persistent scratch (locals s 4) d values mid dd
    Unique WF Width Rel Probe Lookup Call) as [Values [Locals Post]].
  subst values; intro Run; injection Run as Signal Output; subst r final.
  split; [reflexivity|split; [reflexivity|exact Post]].
Qed.
Theorem nullary_push_call_scratch A D kind schema (key:A) p fuel name growth s persistent scratch on d r final dd :
  (forall a,a=key) -> SchemaWF schema -> recordWidth schema=W 1 ->
  NullaryStore A D kind schema (heap s) on persistent scratch ->
  storeProbe schema (heap s) (W 1) (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;locals s 4;d] ->
  lookup p name=Some (exactNullaryPush (recordArray schema) (slotArray schema) (countAddress schema) growth) ->
  step p (exec p fuel) (nullaryPushCall name (W 1)) s=Ok (r,final) ->
  r=Normal /\ locals final 3=W 0 /\
  NullaryStore A D kind schema (heap final) on persistent (push (fun _ _=>true) scratch key dd (decode (makeHandle schema (W 1) (W 0)))).
Proof.
  intros Unique WF Width Rel Probe Lookup; cbn [nullaryPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [W 1;locals s 4] s) as [[values mid]|err] eqn:Call;
    cbn [bind]; [|discriminate].
  destruct (nullary_push_scratch A D kind schema key p name fuel growth s persistent scratch on (locals s 4) d values mid dd
    Unique WF Width Rel Probe Lookup Call) as [Values [Locals Post]].
  subst values; intro Run; injection Run as Signal Output; subst r final.
  split; [reflexivity|split; [reflexivity|exact Post]].
Qed.
Print Assumptions nullary_push_call_persistent.
Print Assumptions nullary_push_call_scratch.
End AguaLArenaNullaryInternPush.
