(** The store in a single-counter loop follows a prefix of
    loads and calls that leaves the address operands and CTL[0]
    alone. Reuse this across all three division primitives,
    the five pointwise operations and the right shift. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount
  AguaLPendingSliceCopies AguaLPendingSliceDirect AguaCheckerSourceProgram AguaLPendingTempListScratchPosition.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount
  AguaLPendingTempListScratchPosition.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListScratchLoops.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U add sub exec invoke set64.
Definition Range base count s :=
  Below s <= U (locals s base) /\ U (locals s base) < 1099511627776 /\
  U (locals s count) <= 9223372036854775808.
Definition Ready base count i s :=
  Range base count s /\ U (locals s i) < U (locals s count).
Lemma stable base count c :
  protected [base;count] c = true -> Keeps (Range base count) c.
Proof.
  intros Yes k s t Start Run.
  destruct (scratch_frame _ _ _ _ _ Yes Run) as [Loc [Top _]].
  unfold Range. rewrite Top,(Loc base (or_introl eq_refl)),
    (Loc count (or_intror (or_introl eq_refl))). exact Start.
Qed.
Lemma skip_prefix base count i k c tail s :
  clearStores c = true -> protected [base;count;i] c = true ->
  (forall t, Ready base count i t -> Scope k tail t) ->
  Ready base count i s -> Scope k (Seq c tail) s.
Proof.
  intros Clear Yes Next Good. split;[apply quiet_scope;exact Clear|]. intros t Run.
  destruct (scratch_frame _ _ _ _ _ Yes Run) as [Loc [Top _]].
  apply Next. unfold Ready,Range. rewrite Top,(Loc base (or_introl eq_refl)),
    (Loc count (or_intror (or_introl eq_refl))),
    (Loc i (or_intror (or_intror (or_introl eq_refl)))). exact Good.
Qed.
Lemma stored base count i k a tag e tail s :
  clearStores tail = true -> Ready base count i s ->
  Scope k (Seq (St64T a tag (Binary BAdd (Var base) (Var i)) e) tail) s.
Proof.
  intros Clear [[Prior [Limit Max]] Test]. split;[|intros;apply quiet_scope;exact Clear].
  intros _. apply offset;[exact Prior|exact Limit|lia].
Qed.
Lemma sweep base count i k c s :
  protected [base;count] c = true ->
  (forall n u, Ready base count i u -> Scope n c u) ->
  Range base count s ->
  Scope k (While (Compare Ult (Var i) (Var count)) c) s.
Proof.
  intros Good Next Start. refine (steady k (Compare Ult (Var i) (Var count)) c s (Range base count)
    Start (stable _ _ _ Good) _).
  intros n u Held Test. exact (Next _ _ (conj Held (tested _ _ _ Test))).
Qed.
Lemma single base count i k c tail s :
  protected [base;count] c = true -> clearStores tail = true ->
  (forall n u, Ready base count i u -> Scope n c u) ->
  Range base count s ->
  Scope k (Seq (While (Compare Ult (Var i) (Var count)) c) tail) s.
Proof.
  intros Good Clear Next Start.
  split;[exact (sweep _ _ _ _ _ _ Good Next Start)|intros;apply quiet_scope;exact Clear].
Qed.
Lemma carry base count i k c a tag e tail s :
  protected [base;count] c = true -> clearStores tail = true ->
  (forall n u, Ready base count i u -> Scope n c u) ->
  Range base count s ->
  Scope k (Seq (While (Compare Ult (Var i) (Var count)) c)
    (Seq (St64T a tag (Binary BAdd (Var base) (Var count)) e) tail)) s.
Proof.
  intros Good Clear Next Start.
  split;[exact (sweep _ _ _ _ _ _ Good Next Start)|]. intros t Run.
  split;[|intros;apply quiet_scope;exact Clear].
  intros _. assert (Clean : protected [base;count]
    (While (Compare Ult (Var i) (Var count)) c) = true) by exact Good.
  destruct (stable _ _ _ Clean _ _ _ Start Run) as [Prior [Limit Max]].
  exact (offset _ _ _ Prior Limit Max).
Qed.
Lemma current s base count :
  locals s base = poolIndex (poolTop (heap s)) ->
  U (locals s count) <= U (free (heap s)) ->
  U (free (heap s)) < 1099511627776 -> Range base count s.
Proof.
  intros Base Width Max. unfold Range,Below. rewrite Base.
  pose proof (pool_index_bound (poolTop (heap s))). lia.
Qed.
End AguaLPendingTempListScratchLoops.
