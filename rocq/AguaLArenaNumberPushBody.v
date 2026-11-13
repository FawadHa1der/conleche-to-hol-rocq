(** Complete actual numeric-name push: checked two-word append, real
    fingerprint growth, and exact returned index in either storage tier. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaAppend AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
  AguaLArenaNameNumberRelation AguaLArenaNameNumberAppend AguaLArenaNumberPushCode AguaLArenaNumberPushPrefix AguaLArenaNumberPushTail.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaAppend AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
  AguaLArenaNameNumberRelation AguaLArenaNameNumberAppend AguaLArenaNumberPushCode AguaLArenaNumberPushPrefix AguaLArenaNumberPushTail.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberPushBody.
Local Opaque U W fnvPair.
Theorem number_push_body_persistent p fuel s r final persistent scratch d dd :
  locals s 0=W 0 -> NameNumberStore (heap s) false persistent scratch ->
  nameNumberProbe (heap s) (W 0) (locals s 1) (locals s 2)=[W 0;W 0;locals s 3;d] ->
  step p (exec p fuel) (numberPushBody (mapS (lvF 5) (growCode 38 Fingerprint))) s=Ok (r,final) ->
  r=Returned [count (constructorSchema CNum) (heap s) (W 0)] /\ NameNumberStore (heap final) false
    (push pairEq persistent (locals s 1,locals s 2) dd
      (decode (makeHandle (constructorSchema CNum) (W 0) (count (constructorSchema CNum) (heap s) (W 0))))) scratch.
Proof.
  intros Tier Rel Probe Run; unfold numberPushBody in Run.
  destruct (number_push_prefix p (exec p fuel) _ s r final Run) as [mid [Memory [T [Index [Room Tail]]]]].
  rewrite Tier in Memory,T,Index,Room.
  pose proof (name_number_append_persistent (heap s) persistent scratch (locals s 1) (locals s 2) (locals s 3) d dd Rel Probe Room) as Appended.
  rewrite <-Memory in Appended.
  destruct (number_push_tail p fuel numberGrowCondition mid r final false _ scratch
    ltac:(rewrite T; reflexivity) Appended Tail) as [Result Store].
  rewrite Index in Result; exact (conj Result Store).
Qed.
Theorem number_push_body_scratch p fuel s r final on persistent scratch d dd :
  locals s 0=W 1 -> NameNumberStore (heap s) on persistent scratch ->
  nameNumberProbe (heap s) (W 1) (locals s 1) (locals s 2)=[W 0;W 0;locals s 3;d] ->
  step p (exec p fuel) (numberPushBody (mapS (lvF 5) (growCode 38 Fingerprint))) s=Ok (r,final) ->
  r=Returned [count (constructorSchema CNum) (heap s) (W 1)] /\ NameNumberStore (heap final) on
    persistent (push pairEq scratch (locals s 1,locals s 2) dd
      (decode (makeHandle (constructorSchema CNum) (W 1) (count (constructorSchema CNum) (heap s) (W 1))))).
Proof.
  intros Tier Rel Probe Run; unfold numberPushBody in Run.
  destruct (number_push_prefix p (exec p fuel) _ s r final Run) as [mid [Memory [T [Index [Room Tail]]]]].
  rewrite Tier in Memory,T,Index,Room.
  pose proof (name_number_append_scratch (heap s) on persistent scratch (locals s 1) (locals s 2) (locals s 3) d dd Rel Probe Room) as Appended.
  rewrite <-Memory in Appended.
  destruct (number_push_tail p fuel numberGrowCondition mid r final on persistent _
    ltac:(rewrite T; reflexivity) Appended Tail) as [Result Store].
  rewrite Index in Result; exact (conj Result Store).
Qed.
Print Assumptions number_push_body_persistent.
Print Assumptions number_push_body_scratch.
End AguaLArenaNumberPushBody.
