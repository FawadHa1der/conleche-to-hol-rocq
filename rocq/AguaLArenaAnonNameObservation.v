(** Actual anonymous-name append preserves all string/number records and
    every pooled byte while updating the selected anonymous table count. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaNullaryAppend AguaLArenaNameGraph AguaLArenaNameGraphAppend
  AguaLArenaNamePhysical AguaLArenaNameAppendFrames.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaNullaryAppend AguaLArenaNameGraph AguaLArenaNameGraphAppend
  AguaLArenaNamePhysical AguaLArenaNameAppendFrames.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAnonNameObservation.
Definition withAnonRows rows tb := NameTables tb (strRows rows) (numRows rows).
Definition withAnonGraph graph persistent scratch := NameGraph
  (withAnonRows (persistentNames graph) persistent) (withAnonRows (scratchNames graph) scratch) (nameScratchOpen graph).
Lemma with_anon_rows_same rows : withAnonRows rows (anonRows rows)=rows.
Proof. destruct rows; reflexivity. Qed.
Lemma with_anon_graph_persistent graph dd h :
  withAnonGraph graph (push (fun _ _=>true) (anonRows (persistentNames graph)) tt dd h) (anonRows (scratchNames graph))=
  appendNameGraph graph false NodeAnon dd h.
Proof. unfold withAnonGraph,appendNameGraph; rewrite with_anon_rows_same; reflexivity. Qed.
Lemma with_anon_graph_scratch graph dd h :
  withAnonGraph graph (anonRows (persistentNames graph)) (push (fun _ _=>true) (anonRows (scratchNames graph)) tt dd h)=
  appendNameGraph graph true NodeAnon dd h.
Proof. unfold withAnonGraph,appendNameGraph; rewrite with_anon_rows_same; reflexivity. Qed.
Local Opaque U W.
Theorem anon_frame_name_tier rows newAnon m mf t u vs j i q :
  ArrayAppendObservation CAnon m mf t vs j i q -> U t<2 -> U u<2 -> NameTierObserved rows m u ->
  U (count (constructorSchema CAnon) mf u)=Z.of_nat (List.length (nodes newAnon)) ->
  NameTierObserved (withAnonRows rows newAnon) mf u.
Proof.
  intros Frame T V Obs Count; constructor; cbn [withAnonRows anonRows strRows numRows].
  - exact Count.
  - rewrite (array_append_other_count CAnon CStr m mf t u vs j i q ltac:(discriminate) T V Frame).
    exact (str_count rows m u Obs).
  - rewrite (array_append_other_count CAnon CNum m mf t u vs j i q ltac:(discriminate) T V Frame).
    exact (num_count rows m u Obs).
  - intros n key At; eapply array_append_string_record with (c:=CAnon); [discriminate|exact Frame|exact (str_record rows m u Obs n key At)].
  - intros n key At; eapply array_append_number_record with (c:=CAnon); [discriminate|exact Frame|exact (num_record rows m u Obs n key At)].
Qed.
Theorem anon_frame_name_observed graph m mf t vs j i q on persistent scratch :
  ArrayAppendObservation CAnon m mf t vs j i q -> U t<2 -> NameObserved graph m ->
  NullaryStore unit word NameKind (constructorSchema CAnon) mf on persistent scratch ->
  NameObserved (withAnonGraph graph persistent scratch) mf.
Proof.
  intros Frame T [Flag [P S]] [_ [_ [PR [SR Layout]]]]; split.
  - rewrite (array_append_open CAnon m mf t vs j i q T Frame); exact Flag.
  - split.
    + eapply anon_frame_name_tier; [exact Frame|exact T|reflexivity|exact P|exact (proj1 PR)].
    + eapply anon_frame_name_tier; [exact Frame|exact T|reflexivity|exact S|exact (proj1 SR)].
Qed.
Print Assumptions anon_frame_name_observed.
End AguaLArenaAnonNameObservation.
