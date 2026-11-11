(** Cross-constructor counter, flag and column observations derived from the
    proved full source-call footprint and actual constructor separation. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaAppend AguaLArenaAppendControl AguaLArenaConstructorAppendFrame.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaAppend AguaLArenaAppendControl AguaLArenaConstructorAppendFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaColumnOtherObservations.
Definition ColumnAppendObservation c col m mf t vs j i q := forall a,
  arr a<>col -> arr a<>slotArray (constructorSchema c) ->
  words mf a=words (appendRecord (constructorSchema c) m t vs j i q) a.
Local Opaque U W.
Theorem column_push_other_count c col m mf t vs j i q d u :
  ColumnAppendObservation c col m mf t vs j i q -> col<>1%nat ->
  c<>d -> U t<2 -> U u<2 -> count (constructorSchema d) mf u=count (constructorSchema d) m u.
Proof.
  intros Frame Column Different T V; unfold count,readWord.
  pose proof (constructor_slot_not_ctl c) as NotControl.
  rewrite (Frame (tier0 1)) by (cbn [tier0 arr]; congruence).
  change (count (constructorSchema d) (appendRecord (constructorSchema c) m t vs j i q) u=count (constructorSchema d) m u).
  now apply append_other_constructor_count.
Qed.
Theorem column_push_open_flag c col m mf t vs j i q :
  ColumnAppendObservation c col m mf t vs j i q -> col<>1%nat -> U t<2 ->
  readWord mf (tier0 1) (W 1)=readWord m (tier0 1) (W 1).
Proof.
  intros Frame Column T; unfold readWord.
  pose proof (constructor_slot_not_ctl c) as NotControl.
  rewrite (Frame (tier0 1)) by (cbn [tier0 arr]; congruence).
  apply append_open; [apply constructor_schema_wf|exact T].
Qed.
Theorem column_push_other_column c col m mf t vs j i q other u :
  ColumnAppendObservation c col m mf t vs j i q -> other<>col ->
  other<>recordArray (constructorSchema c) -> other<>slotArray (constructorSchema c) -> other<>1%nat ->
  words mf (tierA other u)=words m (tierA other u).
Proof.
  intros Frame Column R S C; rewrite (Frame (tierA other u)) by assumption.
  apply append_array_frame; intro E; apply (f_equal arr) in E; cbn [tierA tier0 arr] in E; congruence.
Qed.
Print Assumptions column_push_other_count.
Print Assumptions column_push_other_column.
End AguaLArenaColumnOtherObservations.
