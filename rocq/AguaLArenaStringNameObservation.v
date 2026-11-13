(** The four-word string-name append preserves anonymous/numeric tables,
    including every referenced pool byte, and installs its full new record view. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaPairFind AguaLArenaNameGraph AguaLArenaNameGraphAppend
  AguaLArenaNamePhysical AguaLArenaNameAppendFrames AguaLArenaNameStringRecord AguaLArenaNameStringRelation.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaPairFind AguaLArenaNameGraph AguaLArenaNameGraphAppend
  AguaLArenaNamePhysical AguaLArenaNameAppendFrames AguaLArenaNameStringRecord AguaLArenaNameStringRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringNameObservation.
Definition withStrRows rows tb := NameTables (anonRows rows) tb (numRows rows).
Definition withStrGraph graph persistent scratch := NameGraph
  (withStrRows (persistentNames graph) persistent) (withStrRows (scratchNames graph) scratch) (nameScratchOpen graph).
Lemma with_str_rows_same rows : withStrRows rows (strRows rows)=rows.
Proof. destruct rows; reflexivity. Qed.
Lemma with_str_graph_persistent graph pre str dd h :
  withStrGraph graph (push nameStrEq (strRows (persistentNames graph)) (pre,str) dd h) (strRows (scratchNames graph))=
  appendNameGraph graph false (NodeStr pre str) dd h.
Proof. unfold withStrGraph,appendNameGraph; rewrite with_str_rows_same; reflexivity. Qed.
Lemma with_str_graph_scratch graph pre str dd h :
  withStrGraph graph (strRows (persistentNames graph)) (push nameStrEq (strRows (scratchNames graph)) (pre,str) dd h)=
  appendNameGraph graph true (NodeStr pre str) dd h.
Proof. unfold withStrGraph,appendNameGraph; rewrite with_str_rows_same; reflexivity. Qed.
Local Opaque U W.
Theorem str_frame_name_tier rows newStr m mf t u vs j i q :
  ArrayAppendObservation CStr m mf t vs j i q -> U t<2 -> U u<2 -> NameTierObserved rows m u ->
  NameStringTier mf u newStr -> NameTierObserved (withStrRows rows newStr) mf u.
Proof.
  intros Frame T V Obs Rel; destruct Rel as [Count [Cap [Room [Records Rest]]]].
  constructor; cbn [withStrRows anonRows strRows numRows].
  - rewrite (array_append_other_count CStr CAnon m mf t u vs j i q ltac:(discriminate) T V Frame).
    exact (anon_count rows m u Obs).
  - exact Count.
  - rewrite (array_append_other_count CStr CNum m mf t u vs j i q ltac:(discriminate) T V Frame).
    exact (num_count rows m u Obs).
  - intros n key At; exact (proj1 (Records n key At)).
  - intros n key At; eapply array_append_number_record with (c:=CStr);
      [discriminate|exact Frame|exact (num_record rows m u Obs n key At)].
Qed.
Theorem str_frame_name_observed graph m mf t vs j i q on persistent scratch :
  ArrayAppendObservation CStr m mf t vs j i q -> U t<2 -> NameObserved graph m ->
  NameStringStore mf on persistent scratch -> NameObserved (withStrGraph graph persistent scratch) mf.
Proof.
  intros Frame T [Flag [P S]] [_ [_ [PR [SR Layout]]]]; split.
  - rewrite (array_append_open CStr m mf t vs j i q T Frame); exact Flag.
  - split.
    + eapply str_frame_name_tier; [exact Frame|exact T|reflexivity|exact P|exact PR].
    + eapply str_frame_name_tier; [exact Frame|exact T|reflexivity|exact S|exact SR].
Qed.
Print Assumptions str_frame_name_observed.
End AguaLArenaStringNameObservation.
