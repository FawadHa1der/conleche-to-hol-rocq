(** Sweep lookup paths remain above the descending cursor; preserving live
    value words there preserves every previously found node. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpModel
  AguaLArenaGrowthValues AguaLArenaGrowUpPath AguaLArenaSweepInvariant.
Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpModel AguaLArenaGrowthValues AguaLArenaGrowUpPath AguaLArenaSweepInvariant.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSweepPaths.
Theorem found_top_lower a ob n bt hs cursor next m x : U next<=U cursor ->
  FoundT a ob n bt hs cursor m x -> FoundT a ob n bt hs next m x.
Proof. intros Lower [Home Path]; split; [lia|exact Path]. Qed.
Theorem found_top_live_frame a ob n bt c hs cursor m mf x : U bt+U c+1<halfModulus -> U x<U c ->
  (forall j,U j<U n -> U cursor<=U j -> LiveU bt (upRead m a ob j) -> upRead mf a ob j=upRead m a ob j) ->
  FoundT a ob n bt hs cursor m x -> FoundT a ob n bt hs cursor mf x.
Proof.
  intros Bound X Frame [Home [d [Within [At Path]]]].
  assert (Walk:forall e,(e<=d)%nat -> U (walk n (home (hs x) n) e)<U n /\ U cursor<=U (walk n (home (hs x) n) e)).
  { intros e E; rewrite walk_nowrap by lia; split; lia. }
  split; [exact Home|]; exists d; split; [exact Within|]; split.
  - rewrite Frame; [exact At|exact (proj1 (Walk d (Nat.le_refl _)))|exact (proj2 (Walk d (Nat.le_refl _)))|].
    rewrite At; apply node_word_live with c; assumption.
  - intros e E; rewrite Frame; [exact (Path e E)|apply (proj1 (Walk e (Nat.lt_le_incl _ _ E)))|
      apply (proj2 (Walk e (Nat.lt_le_incl _ _ E)))|exact (Path e E)].
Qed.
Print Assumptions found_top_live_frame.
End AguaLArenaSweepPaths.
