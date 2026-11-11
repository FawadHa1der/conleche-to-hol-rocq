(** A live entry already at its doubled-table home stays in place and
    obtains a zero-length lookup path while the sweep cursor advances. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpModel AguaLArenaGrowSweepModel
  AguaLArenaGrowthValues AguaLArenaSweepInvariant AguaLArenaSweepPaths.
Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpModel AguaLArenaGrowSweepModel
  AguaLArenaGrowthValues AguaLArenaSweepInvariant AguaLArenaSweepPaths.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSweepKeep.
Local Opaque U W add sub.
Lemma node_index_exact bt c x : U bt+U c+1<halfModulus -> U x<U c ->
  sub (sub (nodeWord bt x) bt) (W 1)=x.
Proof.
  intros Bound X; pose proof (U_range bt); pose proof (U_range x); apply U_injective.
  rewrite !sub_unsigned,(node_word_value bt c x Bound X),one_unsigned.
  replace (U bt+U x+1-U bt) with (U x+1) by ring.
  rewrite (Z.mod_small (U x+1) wordModulus) by (unfold wordModulus,halfModulus in *; lia).
  replace (U x+1-1) with (U x) by ring; apply Z.mod_small,U_range.
Qed.
Theorem top_keep a ob n oldn bt c KP hs m0 m cursor i ranges x : U bt+U c+1<halfModulus ->
  U oldn<=U n -> U i+1=U cursor -> TopInv a ob n oldn bt c KP hs m0 m cursor ranges ->
  U x<U c -> upRead m a ob i=nodeWord bt x -> KP x (sweepKey a ob i m) -> home (hs x) n=i ->
  TopInv a ob n oldn bt c KP hs m0 m i ranges.
Proof.
  intros Bound Upper Step [Frame H0 H1 Below Above Nodes Cursor AEnd ABound BEnd BBound] X Source Key Home.
  assert (I:U i<U n) by lia.
  assert (Found:FoundT a ob n bt hs i m x).
  { split; [rewrite Home; reflexivity|]; exists 0%nat; rewrite Home; cbn [walk]; split; [lia|split; [exact Source|intros; lia]]. }
  constructor; try assumption.
  - intros j J; apply Below; lia.
  - intros j Lower J; destruct (Z.eq_dec (U j) (U i)) as [Here|Else].
    + apply U_injective in Here; subst j; unfold AguaLArenaReinsertInvariant.AguaLArenaReinsertInvariant.RawSlotOK.
      rewrite Source; right; left; split; [apply node_word_live with c; assumption|]; split.
      * rewrite (node_word_value bt c x Bound X); lia.
      * rewrite (node_index_exact bt c x Bound X); exact Key.
    + apply Above; lia.
  - intros y Y; destruct (Nodes y Y) as [[j [Before At]]|[Marked|OldFound]].
    + destruct (Z.lt_ge_cases (U j) (U i)) as [BeforeI|AtI].
      * left; exists j; exact (conj BeforeI At).
      * assert (Same:j=i) by (apply U_injective; lia); subst j.
        assert (YX:y=x) by (apply node_word_injective with bt c; try assumption; rewrite <-At; exact Source).
        subst y; right; right; exact Found.
    + right; left; exact Marked.
    + right; right; apply found_top_lower with cursor; [lia|exact OldFound].
  - lia.
  - destruct AEnd; [left; assumption|right; lia].
  - destruct BEnd; [left; assumption|right; lia].
Qed.
Print Assumptions top_keep.
End AguaLArenaSweepKeep.
