(** Each of the nineteen distinct scratch arrays receives exactly its own
    vacate transformation. Other arrays need no layout or capacity premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaSlots
  AguaLArenaGrowZeroCode AguaLArenaScratchResetCode AguaLArenaScratchResetMemory
  AguaLArenaScratchResetFrame.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaSlots
  AguaLArenaGrowZeroCode AguaLArenaScratchResetCode AguaLArenaScratchResetMemory
  AguaLArenaScratchResetFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaScratchResetSelectedArray.
Lemma scratch_zero_stores_array_congruent sa offsets tier cursor m t :
  words m(tierA sa tier)=words t(tierA sa tier) ->
  words(zeroStoresMem sa m tier cursor offsets)(tierA sa tier)=
  words(zeroStoresMem sa t tier cursor offsets)(tierA sa tier).
Proof.
  revert m t;induction offsets as[|off rest IH];intros m t Same;[exact Same|].
  cbn[zeroStoresMem];apply IH;cbn[set64 words];now rewrite Same.
Qed.
Lemma scratch_zero_memory_array_congruent sa n tier cursor m t :
  words m(tierA sa tier)=words t(tierA sa tier) ->
  words(scratchZeroMemory sa n tier cursor m)(tierA sa tier)=
  words(scratchZeroMemory sa n tier cursor t)(tierA sa tier).
Proof.
  revert cursor m t;induction n as[|n IH];intros cursor m t Same;[exact Same|].
  cbn[scratchZeroMemory];apply IH, scratch_zero_stores_array_congruent;exact Same.
Qed.
Lemma scratch_vac_array_congruent sa m t :
  words m(tierA sa(W 1))=words t(tierA sa(W 1)) ->
  words(scratchVacMemory sa m)(tierA sa(W 1))=
  words(scratchVacMemory sa t)(tierA sa(W 1)).
Proof.
  intro Same.
  assert(Count:slotCount sa m(W 1)=slotCount sa t(W 1)).
  { unfold slotCount,AguaLArenaMemory.AguaLArenaMemory.readWord;now rewrite Same. }
  assert(Start:slotStart sa m(W 1)=slotStart sa t(W 1)).
  { unfold slotStart,slotOffset,AguaLArenaMemory.AguaLArenaMemory.readWord;now rewrite Same. }
  unfold scratchVacMemory;rewrite Count,Start.
  apply scratch_zero_memory_array_congruent;exact Same.
Qed.
Lemma scratch_vac_other_array selected sa m : selected<>sa ->
  words(scratchVacMemory sa m)(tierA selected(W 1))=words m(tierA selected(W 1)).
Proof.
  intro Different;unfold scratchVacMemory.
  apply(proj2(proj2(proj2(scratch_zero_memory_frame _ _ _ _ _)))).
  intro Same;apply(f_equal arr)in Same;exact(Different Same).
Qed.
Theorem scratch_vac_list_selected arrays selected m :
  NoDup arrays -> In selected arrays ->
  words(scratchVacList arrays m)(tierA selected(W 1))=
  words(scratchVacMemory selected m)(tierA selected(W 1)).
Proof.
  revert m;induction arrays as[|sa rest IH];intros m Distinct Member;[contradiction|].
  inversion Distinct as[|head tail Outside TailDistinct];subst.
  destruct(Nat.eq_dec selected sa)as[Same|Different].
  - subst selected;rewrite scratch_vac_list_step.
    apply(proj2(proj2(proj2(scratch_vac_list_frame rest(scratchVacMemory sa m))))).
    intros other Other Same;apply(f_equal arr)in Same;cbn[tierA arr]in Same.
    apply Outside;now rewrite Same.
  - rewrite scratch_vac_list_step;rewrite IH by (try exact TailDistinct;destruct Member;congruence).
    apply scratch_vac_array_congruent,scratch_vac_other_array;exact Different.
Qed.
Lemma scratch_slots_distinct : NoDup scratchSlots.
Proof.
  unfold scratchSlots;repeat(apply NoDup_cons;[cbn;intuition discriminate|]);constructor.
Qed.
Lemma scratch_words_set64_other m written observed index value : observed<>written ->
  words(set64 m written index value)observed=words m observed.
Proof.
  intro Different;cbn[set64 words];destruct(tierEq observed written)eqn:Same;
    [|reflexivity].
  apply AguaLBceFacts.AguaLBceFacts.tierEq_eq in Same;contradiction.
Qed.
Lemma scratch_zero_ctl_array controls m a : a<>tier0 1 ->
  words(scratchZeroCtlMemory controls m)a=words m a.
Proof.
  intro Different;revert m;induction controls as[|index rest IH];intro m;[reflexivity|].
  cbn[scratchZeroCtlMemory];rewrite IH;apply scratch_words_set64_other;exact Different.
Qed.
Lemma scratch_tail_scratch_array m f sa :
  words(scratchTailMemory m f)(tierA sa(W 1))=words m(tierA sa(W 1)).
Proof.
  unfold scratchTailMemory,scratchTopMemory.
  rewrite scratch_words_set64_other by discriminate.
  unfold scratchSavedMemory;destruct(eqb _ _).
  all:try rewrite scratch_words_set64_other by discriminate.
  all:unfold scratchMemoryA;rewrite scratch_zero_ctl_array by
    (change(Tiered sa true<>Tiered 1 false);discriminate).
  all:rewrite !scratch_words_set64_other by discriminate;reflexivity.
Qed.
Theorem scratch_reset_scratch_array m f sa : In sa scratchSlots ->
  words(scratchResetMemory m f)(tierA sa(W 1))=
  if U scratchLimit<=?U(AguaLArenaMemory.AguaLArenaMemory.readWord m(tier0 1)(W 62))
  then words(scratchVacMemory sa m)(tierA sa(W 1)) else words m(tierA sa(W 1)).
Proof.
  intro Selected;unfold scratchResetMemory;rewrite scratch_tail_scratch_array.
  unfold scratchPreMemory;destruct(U scratchLimit<=?U _);[|reflexivity].
  rewrite scratch_words_set64_other by discriminate.
  apply scratch_vac_list_selected;[apply scratch_slots_distinct|exact Selected].
Qed.
Theorem scratch_reset_scratch_read m f sa q : In sa scratchSlots ->
  AguaLArenaMemory.AguaLArenaMemory.readWord(scratchResetMemory m f)(tierA sa(W 1))q=
  if U scratchLimit<=?U(AguaLArenaMemory.AguaLArenaMemory.readWord m(tier0 1)(W 62))
  then AguaLArenaMemory.AguaLArenaMemory.readWord(scratchVacMemory sa m)(tierA sa(W 1))q
  else AguaLArenaMemory.AguaLArenaMemory.readWord m(tierA sa(W 1))q.
Proof.
  intro Selected;unfold AguaLArenaMemory.AguaLArenaMemory.readWord.
  rewrite scratch_reset_scratch_array by exact Selected;destruct(U scratchLimit<=?U _);reflexivity.
Qed.
End AguaLArenaScratchResetSelectedArray.
Print Assumptions AguaLArenaScratchResetSelectedArray.scratch_reset_scratch_array.
