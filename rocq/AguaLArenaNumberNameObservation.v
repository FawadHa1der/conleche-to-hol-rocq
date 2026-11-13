(** The two-word numeric-name append preserves anonymous/string tables,
    including every referenced pool byte, and installs its full new record view. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaPairFind AguaLArenaNameGraph AguaLArenaNameGraphAppend
  AguaLArenaNamePhysical AguaLArenaNameAppendFrames AguaLArenaNameNumberRelation.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaPairFind AguaLArenaNameGraph AguaLArenaNameGraphAppend
  AguaLArenaNamePhysical AguaLArenaNameAppendFrames AguaLArenaNameNumberRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberNameObservation.
Definition withNumRows rows tb := NameTables (anonRows rows) (strRows rows) tb.
Definition withNumGraph graph persistent scratch := NameGraph
  (withNumRows (persistentNames graph) persistent) (withNumRows (scratchNames graph) scratch) (nameScratchOpen graph).
Lemma with_num_rows_same rows : withNumRows rows (numRows rows)=rows.
Proof. destruct rows; reflexivity. Qed.
Lemma with_num_graph_persistent graph pre num dd h :
  withNumGraph graph (push pairEq (numRows (persistentNames graph)) (pre,num) dd h) (numRows (scratchNames graph))=
  appendNameGraph graph false (NodeNum pre num) dd h.
Proof. unfold withNumGraph,appendNameGraph; rewrite with_num_rows_same; reflexivity. Qed.
Lemma with_num_graph_scratch graph pre num dd h :
  withNumGraph graph (numRows (persistentNames graph)) (push pairEq (numRows (scratchNames graph)) (pre,num) dd h)=
  appendNameGraph graph true (NodeNum pre num) dd h.
Proof. unfold withNumGraph,appendNameGraph; rewrite with_num_rows_same; reflexivity. Qed.
Local Opaque U W.
Theorem num_frame_name_tier rows newNum m mf t u vs j i q :
  ArrayAppendObservation CNum m mf t vs j i q -> U t<2 -> U u<2 -> NameTierObserved rows m u ->
  NameNumberTier mf u newNum -> NameTierObserved (withNumRows rows newNum) mf u.
Proof.
  intros Frame T V Obs Rel; destruct Rel as [Count [Cap [Room [Records Rest]]]].
  constructor; cbn [withNumRows anonRows strRows numRows].
  - rewrite (array_append_other_count CNum CAnon m mf t u vs j i q ltac:(discriminate) T V Frame).
    exact (anon_count rows m u Obs).
  - rewrite (array_append_other_count CNum CStr m mf t u vs j i q ltac:(discriminate) T V Frame).
    exact (str_count rows m u Obs).
  - exact Count.
  - intros n key At; eapply array_append_string_record with (c:=CNum); [discriminate|exact Frame|exact (str_record rows m u Obs n key At)].
  - exact Records.
Qed.
Theorem num_frame_name_observed graph m mf t vs j i q on persistent scratch :
  ArrayAppendObservation CNum m mf t vs j i q -> U t<2 -> NameObserved graph m ->
  NameNumberStore mf on persistent scratch -> NameObserved (withNumGraph graph persistent scratch) mf.
Proof.
  intros Frame T [Flag [P S]] [_ [_ [PR [SR Layout]]]]; split.
  - rewrite (array_append_open CNum m mf t vs j i q T Frame); exact Flag.
  - split.
    + eapply num_frame_name_tier; [exact Frame|exact T|reflexivity|exact P|exact PR].
    + eapply num_frame_name_tier; [exact Frame|exact T|reflexivity|exact S|exact SR].
Qed.
Print Assumptions num_frame_name_observed.
End AguaLArenaNumberNameObservation.
