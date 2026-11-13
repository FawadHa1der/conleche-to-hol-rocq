(** Complete actual string-name push: checked four-word append, real
    fingerprint growth, and exact returned index in either storage tier. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaAppend AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
  AguaLArenaNameGraphAppend AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringRelation AguaLArenaNameStringAppend AguaLArenaStringPushCode AguaLArenaStringPushPrefix AguaLArenaStringPushTail.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaAppend AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
  AguaLArenaNameGraphAppend AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringRelation AguaLArenaNameStringAppend AguaLArenaStringPushCode AguaLArenaStringPushPrefix AguaLArenaStringPushTail.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringPushBody.
Local Opaque U W fnvPair.
Theorem string_push_body_persistent p fuel s r final persistent scratch d dd :
  locals s 0=W 0 -> NameStringStore (heap s) false persistent scratch ->
  locals s 4=nameStringHash (locals s 1) (namePoolBytes (heap s) (locals s 2) (locals s 3)) ->
  nameStringProbe (heap s) (W 0) (locals s 1) (locals s 2) (locals s 3)=[W 0;W 0;locals s 5;d] ->
  step p (exec p fuel) (stringPushBody (mapS (lvF 7) (growCode 36 Fingerprint))) s=Ok (r,final) ->
  r=Returned [count (constructorSchema CStr) (heap s) (W 0)] /\ NameStringStore (heap final) false
    (push nameStrEq persistent (locals s 1,namePoolBytes (heap s) (locals s 2) (locals s 3)) dd
      (decode (makeHandle (constructorSchema CStr) (W 0) (count (constructorSchema CStr) (heap s) (W 0))))) scratch.
Proof.
  intros Tier Rel Hash Probe Run; unfold stringPushBody in Run.
  destruct (string_push_prefix p (exec p fuel) _ s r final Run) as [mid [Memory [T [Index [Room Tail]]]]].
  rewrite Tier in Memory,T,Index,Room; rewrite Hash in Memory.
  pose proof (name_string_append_persistent (heap s) persistent scratch (locals s 1) (locals s 2) (locals s 3) (locals s 5) d dd Rel Probe Room) as Appended.
  rewrite <-Memory in Appended.
  destruct (string_push_tail p fuel stringGrowCondition mid r final false _ scratch
    ltac:(rewrite T; reflexivity) Appended Tail) as [Result Store].
  rewrite Index in Result; exact (conj Result Store).
Qed.
Theorem string_push_body_scratch p fuel s r final on persistent scratch d dd :
  locals s 0=W 1 -> NameStringStore (heap s) on persistent scratch ->
  locals s 4=nameStringHash (locals s 1) (namePoolBytes (heap s) (locals s 2) (locals s 3)) ->
  nameStringProbe (heap s) (W 1) (locals s 1) (locals s 2) (locals s 3)=[W 0;W 0;locals s 5;d] ->
  step p (exec p fuel) (stringPushBody (mapS (lvF 7) (growCode 36 Fingerprint))) s=Ok (r,final) ->
  r=Returned [count (constructorSchema CStr) (heap s) (W 1)] /\ NameStringStore (heap final) on
    persistent (push nameStrEq scratch (locals s 1,namePoolBytes (heap s) (locals s 2) (locals s 3)) dd
      (decode (makeHandle (constructorSchema CStr) (W 1) (count (constructorSchema CStr) (heap s) (W 1))))).
Proof.
  intros Tier Rel Hash Probe Run; unfold stringPushBody in Run.
  destruct (string_push_prefix p (exec p fuel) _ s r final Run) as [mid [Memory [T [Index [Room Tail]]]]].
  rewrite Tier in Memory,T,Index,Room; rewrite Hash in Memory.
  pose proof (name_string_append_scratch (heap s) on persistent scratch (locals s 1) (locals s 2) (locals s 3) (locals s 5) d dd Rel Probe Room) as Appended.
  rewrite <-Memory in Appended.
  destruct (string_push_tail p fuel stringGrowCondition mid r final on persistent _
    ltac:(rewrite T; reflexivity) Appended Tail) as [Result Store].
  rewrite Index in Result; exact (conj Result Store).
Qed.
Print Assumptions string_push_body_persistent.
Print Assumptions string_push_body_scratch.
End AguaLArenaStringPushBody.
