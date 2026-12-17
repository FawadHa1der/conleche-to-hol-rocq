(** Temporary level allocation preserves successor rows and the vector
    used by lp_lookup. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
  AguaLTemporaryLevelMemory AguaLTemporaryLevelRecord AguaLPendingExprRows
  AguaLPendingTempHandles AguaLPendingTempReads AguaLPendingTempLookup
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
  AguaLTemporaryLevelMemory AguaLTemporaryLevelRecord AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempSubFrame.
Module R := AguaLPendingTempReads.
Module V := AguaLPendingTempLookup.
Local Notation P := AguaCheckerSourceProgram.
Definition Keep m t := Preserved m t /\ TemporaryLevelFrame m t.
Definition Reply m r t := Keep m (heap t) /\ Handle (heap t) (hd (W 0) (retVal r)).
Lemma diff1 : W 1 <> W 192.
Proof. intro H. apply (f_equal U) in H. change (1 = 192) in H. discriminate H. Qed.
Lemma diff6 u : U u < 2 -> add (W 6) u <> W 192.
Proof.
  intros Small Eq. apply (f_equal U) in Eq. rewrite add_unsigned in Eq.
  change ((6 + U u) mod wordModulus = 192) in Eq.
  pose proof (U_range u). unfold wordModulus in *. rewrite Z.mod_small in Eq by lia. lia.
Qed.
Local Opaque AguaCheckerSourceProgram U W add invoke exec.
Lemma unchanged m : Keep m m.
Proof. split;[exact (same _)|constructor;[apply word_store_refl|intros;reflexivity]]. Qed.
Lemma compose m u t : Keep m u -> Keep u t -> Keep m t.
Proof.
  intros [A B] [C D]. exact (conj (trans _ _ _ A C) (temporary_level_frame_trans _ _ _ B D)).
Qed.
Lemma vector m t p n : Keep m t -> V.Span m p n -> V.Span t p n.
Proof.
  intros [_ [[Arrays _ _ _] _]] Before j x Inside Load.
  unfold V.cell,ld64 in Load.
  rewrite Arrays in Load by (cbn;intros [H|[H|H]];[discriminate|discriminate|contradiction]).
  exact (Before j x Inside Load).
Qed.
Lemma width m t : Keep m t -> R.Succ m -> R.Succ t.
Proof.
  intros [_ [[Arrays _ _ _] C]] Before u i x Small Open Count Load.
  rewrite (C _ diff1) in Open. rewrite (C _ (diff6 _ Small)) in Count.
  unfold ld64 in Load.
  rewrite Arrays in Load by (cbn;intros [H|[H|H]];[discriminate|discriminate|contradiction]).
  exact (Before u i x Small Open Count Load).
Qed.
Lemma made k s tag a b vs t :
  tag <> W 4 -> Handle (heap s) a -> Handle (heap s) b ->
  invoke P (exec P k) "lh_mk" [tag;a;b] s = Ok (vs,t) ->
  Keep (heap s) (heap t) /\ Handle (heap t) (hd (W 0) vs).
Proof.
  intros Diff A B Call. destruct (allocate _ _ _ _ _ _ _ Diff A B Call) as [Prefix Tree].
  exact (conj (conj Prefix (proj1 (proj2
    (temporary_level_allocated P _ _ _ _ _ _ _ maker Call)))) Tree).
Qed.
End AguaLPendingTempSubFrame.
Print Assumptions AguaLPendingTempSubFrame.width AguaLPendingTempSubFrame.vector.
