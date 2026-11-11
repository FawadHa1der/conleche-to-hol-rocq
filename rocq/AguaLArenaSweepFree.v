(** Advancing the sweep over an actual stale/free slot preserves every
    node, because an encoded live node cannot occupy that source slot. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaGrowUpModel AguaLArenaGrowthValues
  AguaLArenaSweepInvariant AguaLArenaSweepPaths.
Import X64Words AguaL AguaLArenaGrowUpModel AguaLArenaGrowthValues AguaLArenaSweepInvariant AguaLArenaSweepPaths.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSweepFree.
Theorem top_free a ob n oldn bt c KP hs m0 m cursor i ranges : U bt+U c+1<halfModulus ->
  U i+1=U cursor -> TopInv a ob n oldn bt c KP hs m0 m cursor ranges -> U (upRead m a ob i)<=U bt ->
  TopInv a ob n oldn bt c KP hs m0 m i ranges.
Proof.
  intros Bound Step [Frame H0 H1 Below Above Nodes Cursor AEnd ABound BEnd BBound] Free; constructor; try assumption.
  - intros j J; apply Below; lia.
  - intros j Lower J; destruct (Z.eq_dec (U j) (U i)) as [Here|Else].
    + apply U_injective in Here; subst j; left; exact Free.
    + apply Above; lia.
  - intros x X; destruct (Nodes x X) as [[j [Before At]]|[Marked|Found]].
    + destruct (Z.lt_ge_cases (U j) (U i)) as [BeforeI|AtI].
      * left; exists j; exact (conj BeforeI At).
      * assert (Same:j=i) by (apply U_injective; lia); subst j.
        rewrite At in Free; pose proof (node_word_live bt c x Bound X) as [Live Small]; lia.
    + right; left; exact Marked.
    + right; right; apply found_top_lower with cursor; [lia|exact Found].
  - lia.
  - destruct AEnd; [left; assumption|right; lia].
  - destruct BEnd; [left; assumption|right; lia].
Qed.
Print Assumptions top_free.
End AguaLArenaSweepFree.
