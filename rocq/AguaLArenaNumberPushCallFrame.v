(** The actual numeric-name insertion statement has its constructor footprint,
    including the complete optional growth implementation. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaNameNumberRelation AguaLArenaNumberPushCode AguaLArenaPackedInternCode AguaLArenaNumberCallProtected
  AguaLArenaProtectedObservations.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaNameNumberRelation AguaLArenaNumberPushCode AguaLArenaPackedInternCode AguaLArenaNumberCallProtected
  AguaLArenaProtectedObservations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberPushCallFrame.
Local Opaque U W.
Theorem number_push_call_frame p name fuel state tier d r final :
  U tier<2 -> TierLayout (constructorSchema CNum) (heap state) tier ->
  nameNumberProbe (heap state) tier (locals state 0) (locals state 1)=[W 0;W 0;locals state 6;d] ->
  lookup p name=Some completeNumberPush ->
  step p (exec p fuel) (packedPushCall name tier) state=Ok (r,final) -> r=Normal /\ ConstructorFrame CNum (heap state) (heap final).
Proof.
  intros Tier Layout Probe Lookup; cbn [packedPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [tier;locals state 0;locals state 1;locals state 6] state)
    as [[values mid]|err] eqn:Call; cbn [bind]; [|discriminate].
  pose proof (number_call_protected p name fuel state tier (locals state 0) (locals state 1) (locals state 6) d values mid
    Tier Layout Probe Lookup Call) as Frame.
  intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|exact Frame].
Qed.
Print Assumptions number_push_call_frame.
End AguaLArenaNumberPushCallFrame.
