(** Lift low-tier row bounds, not pool contents, through the existing
    ordered prefix. This requires no post-worker store or graph premise. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaStoreReadFrame AguaLArenaScratchResetMemory
  AguaLArenaPool AguaLArenaNamePoolBounded AguaLArenaUniverseListPoolBounded
  AguaLArenaLiteralPoolBounded AguaLPendingGraphBoundary AguaLPendingGraphStore
  AguaLPendingPersistentCode AguaLPendingPersistentFrame AguaLPendingPersistentLevel AguaLPendingScratchPool
  AguaLPendingPhaseB AguaLPendingRange AguaLPendingItem AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaStoreReadFrame AguaLArenaScratchResetMemory
  AguaLArenaPool AguaLArenaNamePoolBounded AguaLArenaUniverseListPoolBounded
  AguaLArenaLiteralPoolBounded AguaLPendingPersistentFrame AguaLPendingPersistentLevel
  AguaLPendingScratchPool AguaLPendingPhaseB AguaLPendingRange AguaLPendingItem.
Open Scope Z_scope.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLPendingPoolHistory.
Module B := AguaLPendingGraphBoundary.
Local Notation P := AguaCheckerSourceProgram.
Lemma initial m :
  PoolSmall m -> U (poolTop m) <= 1099511627776 ->
  NamePoolBounded m -> UniverseListPoolBounded m -> LiteralPoolBounded m -> Ready m.
Proof.
  intros [_ Cap] Top Names Lists Lits. split; [exact Cap|]. split; [|split]; intros i Live.
  - exact (Z.le_trans _ _ _ (Names (W 0) i eq_refl Live) Top).
  - exact (Z.le_trans _ _ _ (Lists (W 0) i eq_refl Live) Top).
  - exact (Z.le_trans _ _ _ (Lits (W 0) i eq_refl Live) Top).
Qed.
Definition Preserved m t :=
  (forall c, count (constructorSchema c) t (W 0) = count (constructorSchema c) m (W 0)) /\
  forall c i j, field (constructorSchema c) t (W 0) i j = field (constructorSchema c) m (W 0) i j.
Lemma carry m t : Preserved m t -> Ready m -> Upper t -> Ready t.
Proof.
  intros [Counts Fields] [_ [Name [Lists Lit]]] Cap.
  split; [exact Cap|]. split; [|split]; intros i H; rewrite Counts in H; rewrite !Fields.
  - exact (Name _ H).
  - exact (Lists _ H).
  - exact (Lit _ H).
Qed.
Lemma compose m t u : Preserved m t -> Preserved t u -> Preserved m u.
Proof.
  intros [A B1] [C D]. split.
  - intro c. exact (eq_trans (C c) (A c)).
  - intros c i j. exact (eq_trans (D c i j) (B1 c i j)).
Qed.
Lemma reset m f : Preserved m (scratchResetMemory m f).
Proof.
  split; [apply B.reset_count|]. intros c i j. apply AguaLPendingGraphStore.field_read.
Qed.
Lemma framed m t : B.Frame m t -> Preserved m t.
Proof.
  intro F. split.
  - intro c. exact (read_frame_count _ _ _ (B.stores _ _ F c) (W 0) eq_refl).
  - intros c i j. exact (read_framed_field _ _ _ _ _ _ (B.stores _ _ F c)).
Qed.
Lemma active m t : Frame m t -> Preserved m t.
Proof.
  intro F. split; [intro c;exact (count_eq _ _ _ F)|].
  intros c i j. exact (field_eq _ _ _ _ _ F).
Qed.

Local Opaque AguaCheckerSourceProgram exec invoke.
Lemma enter k s vs t : invoke P (exec P k) "scratch_enter" [] s = Ok (vs,t) ->
  Ready (heap s) -> Ready (heap t).
Proof.
  intros Run R. destruct (B.entry _ _ _ _ Run) as [_ F].
  exact (carry _ _ (compose _ _ _ (reset _ _) (framed _ _ F)) R
    (AguaLPendingScratchPool.size _ _ _ _ _ _ Run (proj1 R))).
Qed.
Lemma check k v g s vs t : invoke P (exec P k) "check_value_group" [v;g] s = Ok (vs,t) ->
  AguaLPendingPersistentCode.opened (heap s) -> Ready (heap s) -> Ready (heap t).
Proof.
  intros Run H R. exact (carry _ _ (active _ _ (worker _ _ _ _ _ _ H Run)) R
    (AguaLPendingScratchPool.size _ _ _ _ _ _ Run (proj1 R))).
Qed.
Lemma drop k s vs t : invoke P (exec P k) "scratch_drop" [] s = Ok (vs,t) ->
  Ready (heap s) -> Ready (heap t).
Proof.
  intros Run R. destruct (B.dropped _ _ _ _ Run) as (m & F & _ & Last).
  pose proof (AguaLPendingScratchPool.size _ _ _ _ _ _ Run (proj1 R)) as Cap.
  rewrite Last in Cap |- *. exact (carry _ _ (compose _ _ _ (framed _ _ F) (reset _ _)) R Cap).
Qed.
Theorem ordered tag lo hi initial final :
  Ordered tag lo hi initial final -> Ready initial -> Ready final.
Proof.
  intro Order. induction Order as [i m|
    i limit initial fuel start returned middle final Before Small Heap Item Tail IH].
  - trivial.
  - intro R. rewrite <- Heap in R.
    destruct (item_exact _ _ _ _ _ _ Item) as
      (_ & _ & k & _ & _ & evs & entered & g & v & cvs & t & dvs & dropped &
        Enter & _ & _ & Check & Drop & Last).
    apply IH. rewrite Last.
    pose proof (enter _ _ _ _ Enter R) as At.
    pose proof (check _ _ _ _ _ _ Check (proj1 (B.enter _ _ _ _ Enter)) At) as After.
    exact (drop _ _ _ _ Drop After).
Qed.
Lemma pending m n : Ready m -> Ready (heap (pendingState m n)).
Proof.
  intro R. apply (carry m); [|exact R|].
  - unfold pendingState. destruct (X64Words.eqb (globals m 10) (W 0)); split.
    all: intro c; destruct c; intros; reflexivity.
  - unfold pendingState. destruct (X64Words.eqb (globals m 10) (W 0)); exact (proj1 R).
Qed.
End AguaLPendingPoolHistory.
Print Assumptions AguaLPendingPoolHistory.initial AguaLPendingPoolHistory.ordered
  AguaLPendingPoolHistory.pending.
