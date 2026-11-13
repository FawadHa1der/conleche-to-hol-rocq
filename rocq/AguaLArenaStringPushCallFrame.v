(** The complete actual string-name path has the constructor write footprint,
    including real pool hashing and optional fingerprint-table growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaNameStringRelation AguaLArenaStringPushCode AguaLArenaStringInternCode AguaLArenaStringCallProtected
  AguaLArenaProtectedObservations AguaLArenaProtectedMemory.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaNameStringRelation AguaLArenaStringPushCode AguaLArenaStringInternCode AguaLArenaStringCallProtected
  AguaLArenaProtectedObservations AguaLArenaProtectedMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringPushCallFrame.
Local Opaque U W.
Theorem string_push_call_frame p name fuel state tier d r final :
  U tier<2 -> TierLayout (constructorSchema CStr) (heap state) tier ->
  nameStringProbe (heap state) tier (locals state 0) (locals state 1) (locals state 2)=[W 0;W 0;locals state 7;d] ->
  lookup p name=Some completeStringPush ->
  step p (exec p fuel) (stringPushCall name tier) state=Ok (r,final) -> r=Normal /\ ConstructorFrame CStr (heap state) (heap final).
Proof.
  intros Tier Layout Probe Lookup; cbn [stringPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [tier;locals state 0;locals state 1;locals state 2;locals state 3;locals state 7] state)
    as [[values mid]|err] eqn:Call; cbn [bind]; [|discriminate].
  pose proof (string_call_protected p name fuel state tier (locals state 0) (locals state 1) (locals state 2) (locals state 3) (locals state 7) d values mid
    Tier Layout Probe Lookup Call) as Frame.
  intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|exact Frame].
Qed.
Print Assumptions string_push_call_frame.
End AguaLArenaStringPushCallFrame.
