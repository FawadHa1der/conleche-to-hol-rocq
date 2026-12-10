(** The wrap branch finishes at 2^32, after its head writes zero and its
    tail raises the epoch. Initial CTL accessibility comes from actual success. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Strings.String.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory
  AguaLArenaScratchResetCode AguaLArenaScratchResetMemory AguaLArenaScratchResetFrame
  AguaLArenaScratchResetInvoke.
Import ListNotations X64Words AguaL AguaLArenaMemory
  AguaLArenaScratchResetCode AguaLArenaScratchResetMemory AguaLArenaScratchResetFrame
  AguaLArenaScratchResetInvoke.
Open Scope Z_scope.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLArenaScratchResetEpoch.
Lemma scratch_zero_ctl_read controls m index :
  Forall(fun k=>W k<>index)controls ->
  readWord(scratchZeroCtlMemory controls m)(tier0 1)index=readWord m(tier0 1)index.
Proof.
  intro Different;revert m;induction Different as[|k controls Ne Rest IH];intro m;
    [reflexivity|].
  cbn[scratchZeroCtlMemory];rewrite IH;apply read_word_set64_index;exact Ne.
Qed.
Lemma scratch_counts_not_scb : Forall(fun k=>W k<>W 62)scratchCounts.
Proof. unfold scratchCounts;repeat constructor;vm_compute;discriminate. Qed.
Lemma scratch_scb_store m value : bound(W 62)(words m(tier0 1))=true ->
  readWord(set64 m(tier0 1)(W 62)value)(tier0 1)(W 62)=value.
Proof.
  intro Inside;rewrite read_word_set64,eqb_refl,Inside.
  reflexivity.
Qed.
Lemma scratch_memory_a_scb m f : bound(W 62)(words m(tier0 1))=true ->
  readWord(scratchMemoryA m f)(tier0 1)(W 62)=
    add(readWord m(tier0 1)(W 62))scratchEpochStep.
Proof.
  intro Inside;unfold scratchMemoryA.
  rewrite scratch_zero_ctl_read by apply scratch_counts_not_scb.
  rewrite read_word_set64_index by (vm_compute;discriminate).
  apply scratch_scb_store;exact Inside.
Qed.
Lemma scratch_top_scb m f :
  readWord(scratchTopMemory m f)(tier0 1)(W 62)=readWord m(tier0 1)(W 62).
Proof.
  unfold scratchTopMemory.
  rewrite read_word_set64_index by (vm_compute;discriminate).
  unfold scratchSavedMemory;destruct(eqb _ _);[|reflexivity].
  apply read_word_set64_other;discriminate.
Qed.
Lemma scratch_pre_ctl_bound m : bound(W 62)(words m(tier0 1))=true ->
  bound(W 62)(words(scratchPreMemory m)(tier0 1))=true.
Proof.
  intro Inside;unfold scratchPreMemory;destruct(U scratchLimit<=?U(readWord m(tier0 1)(W 62)));
    [|exact Inside].
  unfold bound in *;rewrite AguaLBceState.AguaLBceState.size_set64,scratch_vac_ctl;exact Inside.
Qed.
Theorem scratch_reset_epoch m f : bound(W 62)(words m(tier0 1))=true ->
  readWord(scratchResetMemory m f)(tier0 1)(W 62)=
  if U scratchLimit<=?U(readWord m(tier0 1)(W 62)) then scratchEpochStep
  else add(readWord m(tier0 1)(W 62))scratchEpochStep.
Proof.
  intro Inside;unfold scratchResetMemory,scratchTailMemory.
  rewrite scratch_top_scb,scratch_memory_a_scb by (apply scratch_pre_ctl_bound;exact Inside).
  unfold scratchPreMemory;destruct(U scratchLimit<=?U(readWord m(tier0 1)(W 62)))eqn:Wrap;
    [|reflexivity].
  rewrite scratch_scb_store.
  - reflexivity.
  - rewrite scratch_vac_ctl;exact Inside.
Qed.
Theorem scratch_reset_zero_wrap_epoch p fuel s values final :
  lookup p "scratch_reset"=Some exactScratchReset ->
  invoke p(exec p fuel)"scratch_reset"[W 0]s=Ok(values,final) ->
  (U scratchLimit<=?U(readWord(heap s)(tier0 1)(W 62)))=true ->
  readWord(heap final)(tier0 1)(W 62)=W 4294967296.
Proof.
  intros Code Run Wrap.
  destruct(scratch_reset_success p fuel s values final(W 0)Code Run)
    as[Values[Final Inside]];subst final;cbn[setHeap heap].
  rewrite scratch_reset_epoch by exact Inside;rewrite Wrap;reflexivity.
Qed.
End AguaLArenaScratchResetEpoch.
Print Assumptions AguaLArenaScratchResetEpoch.scratch_reset_zero_wrap_epoch.
