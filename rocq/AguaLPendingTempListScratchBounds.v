(** Two common forms of state occur before stores. The header
    keeps the actual selected length guard meaningful. Paired
    indices may sum to a number above the physical pool limit but
    their machine sum still cannot wrap. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount
  AguaLPendingSliceCopies AguaLPendingSliceDirect AguaCheckerSourceProgram AguaLPendingTempListScratchPosition
  AguaLPendingTempListScratchLoops.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount
  AguaLPendingTempListScratchPosition AguaLPendingTempListScratchLoops.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListScratchBounds.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U add sub exec invoke set64.
Definition Header tag base s :=
  locals s tag = poolTier (poolTop (heap s)) /\
  locals s base = poolIndex (poolTop (heap s)) /\
  U (free (heap s)) < 1099511627776.
Lemma pass_header k tag base a c s :
  clearStores a = true -> protected [tag;base] a = true ->
  (forall t, Header tag base t -> Scope k c t) ->
  Header tag base s -> Scope k (Seq a c) s.
Proof.
  intros Clear Yes Next Start. split;[apply quiet_scope;exact Clear|]. intros t Run.
  apply Next. destruct (transfer _ _ _ _ _ Yes Run) as [Loc [Top Same]].
  unfold Header. rewrite Top,Same,(Loc tag (or_introl eq_refl)),
    (Loc base (or_intror (or_introl eq_refl))). exact Start.
Qed.
Definition space tag base := Binary BSub (Len64T 0 (Var tag)) (Var base).
Lemma ordinary_guard k tag base count cmp c s :
  (cmp = Ult \/ cmp = Ule) ->
  (Range base count s -> Scope k c s) ->
  Header tag base s ->
  Scope k (Seq (Ite (Compare cmp (space tag base) (Var count)) (Stop (Const (W 0))) Skip) c) s.
Proof.
  intros Which Next [Tag [Index Max]]. apply guard. intro Test.
  apply Next. apply current;[exact Index| |exact Max].
  unfold space in Test. cbn [evalC evalE bind] in Test. rewrite Tag,Index in Test.
  injection Test as Fit.
  change (evalCmp cmp (free (heap s)) (locals s count) = false) in Fit.
  destruct Which as [Which|Which]; subst cmp.
  - cbn [evalCmp] in Fit. exact (proj1 (Z.ltb_ge _ _) Fit).
  - cbn [evalCmp] in Fit. apply Z.leb_gt in Fit. lia.
Qed.
Lemma pass_range k base count a c s :
  clearStores a = true -> protected [base;count] a = true ->
  (forall t, Range base count t -> Scope k c t) ->
  Range base count s -> Scope k (Seq a c) s.
Proof.
  intros Clear Yes Next Good. split;[apply quiet_scope;exact Clear|].
  intros t Run. exact (Next t (stable _ _ _ Yes _ _ _ Good Run)).
Qed.
Definition Pair base a b s :=
  locals s base = poolIndex (poolTop (heap s)) /\
  U (locals s a) <= 4611686018427387904 /\
  U (locals s b) <= 4611686018427387904.
Lemma pair_kept base a b c :
  protected [base;a;b] c = true -> Keeps (Pair base a b) c.
Proof.
  intros Yes k s t Start Run.
  destruct (scratch_frame _ _ _ _ _ Yes Run) as [Loc [_ Index]].
  unfold Pair. rewrite Index,(Loc base (or_introl eq_refl)),
    (Loc a (or_intror (or_introl eq_refl))),
    (Loc b (or_intror (or_intror (or_introl eq_refl)))). exact Start.
Qed.
Lemma pass_pair k base a b d c s :
  clearStores d = true -> protected [base;a;b] d = true ->
  (forall t, Pair base a b t -> Scope k c t) ->
  Pair base a b s -> Scope k (Seq d c) s.
Proof.
  intros Clear Yes Next Good. split;[apply quiet_scope;exact Clear|].
  intros t Run. exact (Next t (pair_kept _ _ _ _ Yes _ _ _ Good Run)).
Qed.
Lemma pair_store k base a b ar e v tail s :
  clearStores tail = true -> Pair base a b s ->
  Scope k (Seq (St64T ar e (Binary BAdd (Var base) (Binary BAdd (Var a) (Var b))) v)
    tail) s.
Proof.
  intros Clear [Index [A B]]. split;[|intros;apply quiet_scope;exact Clear].
  intros _. exact (sum_offset _ _ _ _ Index A B).
Qed.
Lemma inner k base a b i body tail s :
  protected [base;a;b] body = true ->
  (forall n u, Pair base i b u -> Scope n body u) ->
  (forall t, Pair base a b t -> Scope k tail t) ->
  Pair base a b s ->
  Scope k (Seq (While (Compare Ult (Var i) (Var a)) body) tail) s.
Proof.
  intros Yes Next Later Start. split.
  - refine (steady k (Compare Ult (Var i) (Var a)) body s (Pair base a b)
      Start (pair_kept _ _ _ _ Yes) _).
    intros n u [Index [A B]] Test. pose proof (tested _ _ _ Test).
    apply Next. split;[exact Index|]. split;[lia|exact B].
  - intros t Run. apply Later.
    assert (Whole : protected [base;a;b]
      (While (Compare Ult (Var i) (Var a)) body) = true) by exact Yes.
    exact (pair_kept _ _ _ _ Whole _ _ _ Start Run).
Qed.
Lemma trailing k base a b i body tail s :
  protected [base;a;b] body = true ->
  (forall n u, Pair base a i u -> Scope n body u) ->
  (forall t, Pair base a b t -> Scope k tail t) ->
  Pair base a b s ->
  Scope k (Seq (While (Compare Ult (Var i) (Var b)) body) tail) s.
Proof.
  intros Yes Next Later Start. split.
  - refine (steady k (Compare Ult (Var i) (Var b)) body s (Pair base a b)
      Start (pair_kept _ _ _ _ Yes) _).
    intros n u [Index [A B]] Test. pose proof (tested _ _ _ Test).
    apply Next. split;[exact Index|]. split;[exact A|lia].
  - intros t Run. apply Later.
    assert (Whole : protected [base;a;b]
      (While (Compare Ult (Var i) (Var b)) body) = true) by exact Yes.
    exact (pair_kept _ _ _ _ Whole _ _ _ Start Run).
Qed.
End AguaLPendingTempListScratchBounds.
