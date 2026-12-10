(** Final NameStringSlices follows from preserved persistent records and
    zero scratch string count, not from preserving old scratch lifetimes. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays AguaLArenaSlots
  AguaLArenaPool AguaLArenaNameStringSlices AguaLArenaScratchResetCode
  AguaLArenaScratchResetMemory AguaLArenaScratchResetInvoke AguaLArenaScratchResetNameFrame
  AguaLArenaScratchResetPoolLaws AguaLArenaScratchResetPoolAccess AguaLArenaScratchResetPoolResult.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays AguaLArenaSlots
  AguaLArenaPool AguaLArenaNameStringSlices AguaLArenaScratchResetCode
  AguaLArenaScratchResetMemory AguaLArenaScratchResetInvoke AguaLArenaScratchResetNameFrame
  AguaLArenaScratchResetPoolLaws AguaLArenaScratchResetPoolAccess AguaLArenaScratchResetPoolResult.
Open Scope Z_scope.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLArenaScratchResetSlices.
Lemma scratch_zero_ctl_preserves_zero controls m index :
  readWord m(tier0 1)index=W 0 ->
  readWord(scratchZeroCtlMemory controls m)(tier0 1)index=W 0.
Proof.
  revert m;induction controls as[|k rest IH];intros m Zero;[exact Zero|].
  cbn[scratchZeroCtlMemory];apply IH;rewrite read_word_set64.
  change((if eqb(W k)index && bound(W k)(words m(tier0 1)) then W 0
    else readWord m(tier0 1)index)=W 0).
  destruct(eqb(W k)index && bound(W k)(words m(tier0 1)));[reflexivity|exact Zero].
Qed.
Lemma scratch_zero_ctl_selected_zero controls m index :
  In index controls -> bound(W index)(words m(tier0 1))=true ->
  readWord(scratchZeroCtlMemory controls m)(tier0 1)(W index)=W 0.
Proof.
  revert m;induction controls as[|k rest IH];intros m Member Inside;[contradiction|].
  cbn[scratchZeroCtlMemory];destruct Member as[Same|Member].
  - subst k;apply scratch_zero_ctl_preserves_zero.
    rewrite read_word_set64,eqb_refl,Inside;reflexivity.
  - apply IH;[exact Member|].
    unfold bound;rewrite size_set64;exact Inside.
Qed.
Lemma scratch_top_other_control m f index : W 0<>index ->
  readWord(scratchTopMemory m f)(tier0 1)index=readWord m(tier0 1)index.
Proof.
  intro Other;unfold scratchTopMemory;rewrite read_word_set64_index by exact Other.
  unfold scratchSavedMemory;destruct(eqb _ _);[|reflexivity].
  apply read_word_set64_other;discriminate.
Qed.
Theorem scratch_reset_string_scratch_count m f :
  bound(W 62)(words m(tier0 1))=true ->
  count(constructorSchema CStr)(scratchResetMemory m f)(W 1)=W 0.
Proof.
  intro Ctl;unfold count.
  change(readWord(scratchResetMemory m f)(tier0 1)(W 37)=W 0).
  unfold scratchResetMemory,scratchTailMemory.
  rewrite scratch_top_other_control by (vm_compute;discriminate).
  unfold scratchMemoryA;apply scratch_zero_ctl_selected_zero.
  - unfold scratchCounts;repeat(first[left;reflexivity|right]).
  - unfold bound;rewrite !size_set64,scratch_pre_sizes.
    unfold bound in Ctl;apply Z.ltb_lt in Ctl;apply Z.ltb_lt.
    change(62<Z.of_nat(List.length(words m(tier0 1))))in Ctl.
    change(37<Z.of_nat(List.length(words m(tier0 1))));lia.
Qed.
Theorem scratch_reset_zero_name_string_slices m :
  PoolOK m -> NameStringSlices m ->
  bound(W 62)(words m(tier0 1))=true -> bound(W 0)(words m(tier0 62))=true ->
  NameStringSlices(scratchResetMemory m(W 0)).
Proof.
  intros OK Slices Ctl Pt0 tier index Tier Inside.
  destruct(tier_small_cases tier Tier)as[Low|High];subst tier.
  - rewrite scratch_reset_persistent_name_count in Inside by (right;left;reflexivity).
    rewrite !scratch_reset_name_field by (right;left;reflexivity).
    apply scratch_reset_zero_persistent_slice;try assumption.
    apply Slices;[rewrite zero_unsigned;lia|exact Inside].
  - rewrite scratch_reset_string_scratch_count in Inside by exact Ctl.
    rewrite zero_unsigned in Inside;pose proof(U_range index);lia.
Qed.
Theorem scratch_reset_success_name_string_slices p fuel s values final :
  lookup p "scratch_reset"=Some exactScratchReset -> PoolOK(heap s) -> NameStringSlices(heap s) ->
  invoke p(exec p fuel)"scratch_reset"[W 0]s=Ok(values,final) -> NameStringSlices(heap final).
Proof.
  intros Code OK Slices Run.
  pose proof(scratch_reset_zero_pt0_room p fuel s values final Code Run)as Pt0.
  destruct(scratch_reset_success p fuel s values final(W 0)Code Run)as[Values[Final Ctl]].
  subst final;cbn[setHeap heap];apply scratch_reset_zero_name_string_slices;assumption.
Qed.
Theorem scratch_reset_success_pool_and_slices p fuel s values final :
  lookup p "scratch_reset"=Some exactScratchReset -> PoolOK(heap s) -> NameStringSlices(heap s) ->
  invoke p(exec p fuel)"scratch_reset"[W 0]s=Ok(values,final) ->
  PoolOK(heap final) /\ NameStringSlices(heap final) /\
  poolTop(heap final)=scratchPersistentTop(heap s) /\
  poolSavedTop(heap final)=scratchPersistentTop(heap s).
Proof.
  intros Code OK Slices Run;split.
  - exact(scratch_reset_success_pool_ok p fuel s values final Code OK Run).
  - split;[exact(scratch_reset_success_name_string_slices p fuel s values final Code OK Slices Run)|].
    exact(scratch_reset_success_frontiers p fuel s values final Code Run).
Qed.
End AguaLArenaScratchResetSlices.
Print Assumptions AguaLArenaScratchResetSlices.scratch_reset_success_name_string_slices.
Print Assumptions AguaLArenaScratchResetSlices.scratch_reset_success_pool_and_slices.
