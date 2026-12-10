(** Exact reset count/flag/epoch consequences and the physical dropped name
    graph. The successful invocation supplies the control accessibility later. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots AguaLArenaNameGraph
  AguaLArenaNamePhysical AguaLArenaScratchResetCode AguaLArenaScratchResetMemory
  AguaLArenaScratchResetFrame AguaLArenaScratchResetEpoch AguaLArenaScratchResetSlotLaws
  AguaLArenaScratchResetNameFrame AguaLArenaScratchResetPoolAccess AguaLArenaScratchResetSlices.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots AguaLArenaNameGraph
  AguaLArenaNamePhysical AguaLArenaScratchResetCode AguaLArenaScratchResetMemory
  AguaLArenaScratchResetFrame AguaLArenaScratchResetEpoch AguaLArenaScratchResetSlotLaws
  AguaLArenaScratchResetNameFrame AguaLArenaScratchResetPoolAccess AguaLArenaScratchResetSlices.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaScratchResetNameControl.
Definition scratchResetNameGraph graph := NameGraph(persistentNames graph)emptyNameTables false.
Lemma scratch_ctl_small_index m k : 0<=k<=62 ->
  bound(W 62)(words m(tier0 1))=true -> bound(W k)(words m(tier0 1))=true.
Proof.
  intros Index Room;unfold bound in *;apply Z.ltb_lt in Room;apply Z.ltb_lt.
  change(62<Z.of_nat(List.length(words m(tier0 1))))in Room.
  rewrite U_W,Z.mod_small;[lia|unfold wordModulus;lia].
Qed.
Theorem scratch_reset_control_zero m f k : In k scratchCounts -> 0<k<=62 ->
  bound(W 62)(words m(tier0 1))=true ->
  readWord(scratchResetMemory m f)(tier0 1)(W k)=W 0.
Proof.
  intros Member Index Ctl;unfold scratchResetMemory,scratchTailMemory.
  rewrite scratch_top_other_control.
  - unfold scratchMemoryA;apply scratch_zero_ctl_selected_zero;[exact Member|].
    unfold bound;rewrite !size_set64,scratch_pre_sizes.
    apply scratch_ctl_small_index;[lia|exact Ctl].
  - intro Same;apply(f_equal U)in Same.
    rewrite zero_unsigned,U_W,Z.mod_small in Same;[lia|unfold wordModulus;lia].
Qed.
Theorem scratch_reset_name_scratch_count m f c : ResetNameConstructor c ->
  bound(W 62)(words m(tier0 1))=true ->
  count(constructorSchema c)(scratchResetMemory m f)(W 1)=W 0.
Proof.
  intros Selected Ctl;destruct Selected as[->|[->|->]];unfold count.
  - change(readWord(scratchResetMemory m f)(tier0 1)(W 35)=W 0).
    apply scratch_reset_control_zero;[unfold scratchCounts;repeat(first[left;reflexivity|right])|lia|exact Ctl].
  - change(readWord(scratchResetMemory m f)(tier0 1)(W 37)=W 0).
    apply scratch_reset_control_zero;[unfold scratchCounts;repeat(first[left;reflexivity|right])|lia|exact Ctl].
  - change(readWord(scratchResetMemory m f)(tier0 1)(W 39)=W 0).
    apply scratch_reset_control_zero;[unfold scratchCounts;repeat(first[left;reflexivity|right])|lia|exact Ctl].
Qed.
Theorem scratch_reset_zero_flag m : bound(W 62)(words m(tier0 1))=true ->
  readWord(scratchResetMemory m(W 0))(tier0 1)(W 1)=W 0.
Proof.
  intro Ctl;unfold scratchResetMemory,scratchTailMemory.
  rewrite scratch_top_other_control by (vm_compute;discriminate).
  unfold scratchMemoryA;rewrite scratch_zero_ctl_read by
    (unfold scratchCounts;repeat constructor;vm_compute;discriminate).
  assert(Room:bound(W 1)(words(set64(scratchPreMemory m)(tier0 1)(W 62)
    (add(readWord(scratchPreMemory m)(tier0 1)(W 62))scratchEpochStep))(tier0 1))=true).
  { unfold bound;rewrite size_set64,scratch_pre_sizes.
    apply scratch_ctl_small_index;[lia|exact Ctl]. }
  rewrite read_word_set64,eqb_refl,Room;reflexivity.
Qed.
Theorem scratch_reset_epoch_bound m f : bound(W 62)(words m(tier0 1))=true ->
  U(readWord(scratchResetMemory m f)(tier0 1)(W 62))<4611686022722355200.
Proof.
  intro Ctl;rewrite scratch_reset_epoch by exact Ctl.
  destruct(U scratchLimit<=?U(readWord m(tier0 1)(W 62)))eqn:Wrap.
  - rewrite reset_epoch_step_unsigned;lia.
  - apply Z.leb_gt in Wrap.
    change(U(readWord m(tier0 1)(W 62))<4611686018427387904)in Wrap.
    rewrite add_unsigned,reset_epoch_step_unsigned,Z.mod_small;
      [lia|pose proof(U_range(readWord m(tier0 1)(W 62)));unfold wordModulus;lia].
Qed.
Theorem scratch_reset_empty_name_observed m : bound(W 62)(words m(tier0 1))=true ->
  NameTierObserved emptyNameTables(scratchResetMemory m(W 0))(W 1).
Proof.
  intro Ctl;constructor.
  - rewrite scratch_reset_name_scratch_count by (try exact Ctl;left;reflexivity);reflexivity.
  - rewrite scratch_reset_name_scratch_count by (try exact Ctl;right;left;reflexivity);reflexivity.
  - rewrite scratch_reset_name_scratch_count by (try exact Ctl;right;right;reflexivity);reflexivity.
  - intros index key Row;change(nth_error [] (Z.to_nat(U index))=Some key)in Row.
    rewrite nth_error_nil in Row;discriminate.
  - intros index key Row;change(nth_error [] (Z.to_nat(U index))=Some key)in Row.
    rewrite nth_error_nil in Row;discriminate.
Qed.
Theorem scratch_reset_name_observed graph m : NameObserved graph m ->
  bound(W 62)(words m(tier0 1))=true ->
  NameObserved(scratchResetNameGraph graph)(scratchResetMemory m(W 0)).
Proof.
  intros[Open[Persistent Scratch]]Ctl;unfold NameObserved,scratchResetNameGraph.
  cbn[persistentNames scratchNames nameScratchOpen];split.
  - rewrite scratch_reset_zero_flag by exact Ctl;reflexivity.
  - split;[apply scratch_reset_persistent_name_observed;exact Persistent|
      apply scratch_reset_empty_name_observed;exact Ctl].
Qed.
End AguaLArenaScratchResetNameControl.
Print Assumptions AguaLArenaScratchResetNameControl.scratch_reset_name_observed.
Print Assumptions AguaLArenaScratchResetNameControl.scratch_reset_epoch_bound.
