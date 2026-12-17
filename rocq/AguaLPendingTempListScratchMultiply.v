(** For the second loop of nat_mul, local 7 plus remaining
    fuel never exceeds 2^62. Together with the first loop bound
    this keeps both the inner stores and the carry above CTL[0]. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount
  AguaLPendingSliceCopies AguaLPendingSliceDirect AguaCheckerSourceProgram AguaLPendingTempListScratchPosition
  AguaLPendingTempListScratchLoops AguaLPendingTempListScratchBounds AguaLPendingTempListScratchClock
  AguaLPendingPoolLists AguaCheckerSourcePart034.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount
  AguaLPendingTempListScratchPosition AguaLPendingTempListScratchLoops AguaLPendingTempListScratchBounds AguaLPendingTempListScratchClock.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListScratchMultiply.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U add sub exec invoke set64.
Definition Counting k s :=
  locals s 13 = poolIndex (poolTop (heap s)) /\
  U (locals s 1) <= 4611686018427387904 /\
  U (locals s 7) + Z.of_nat k <= 4611686018427387904.
Definition Progress c :=
  protected [13%nat;1%nat;7%nat] c = true -> forall k s t,
    Counting (Datatypes.S k) s -> step P (exec P k) c s = Ok (Normal,t) ->
    Counting (Datatypes.S k) t.
Lemma unchanged_counters c : Progress c.
Proof.
  intros Good k s t Start Run.
  destruct (scratch_frame _ _ _ _ _ Good Run) as [Loc [_ Index]].
  unfold Counting. rewrite Index,(Loc 13%nat (or_introl eq_refl)),
    (Loc 1%nat (or_intror (or_introl eq_refl))),
    (Loc 7%nat (or_intror (or_intror (or_introl eq_refl)))). exact Start.
Qed.
Fixpoint last_increment c := match c with
  | Seq a b => protected [13%nat;1%nat;7%nat] a && last_increment b
  | Assign x (Binary BAdd (Var y) (Const n)) =>
      Nat.eqb x 7 && Nat.eqb y 7 && X64Words.eqb n (W 1)
  | _ => false
  end.
Lemma advanced k c s t :
  last_increment c = true -> Counting (Datatypes.S k) s ->
  step P (exec P k) c s = Ok (Normal,t) -> Counting k t.
Proof.
  revert s t. induction c as
    [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
     |es|ys f args|e|g e|a t i e|d i src r n|d i src r n|x src i e classes|a t i e];
    intros s out Good Start Run;cbn [last_increment] in Good;try discriminate Good.
  - destruct e as [w|y|op l r|z j|z j|z|z|cmp l r|data j|g|z tier j|z tier|src j|z tier j|z tier j high];
      try discriminate Good. destruct op;try discriminate Good.
    destruct l as [v|y|op h q|z j|z j|z|z|cmp h q|data j|g|z tier j|z tier|src j|z tier j|z tier j high];
      try discriminate Good.
    destruct r as [n|v|op h q|z j|z j|z|z|cmp h q|data j|g|z tier j|z tier|src j|z tier j|z tier j high];
      try discriminate Good.
    apply andb_true_iff in Good as [Both One].
    apply andb_true_iff in Both as [X Y]. apply Nat.eqb_eq in X. apply Nat.eqb_eq in Y.
    apply X64Words.eqb_spec in One. subst x y n.
    cbn [step evalE bind] in Run. injection Run as Eq. subst out.
    destruct Start as [Index [A B]]. split;[exact Index|]. split;[exact A|].
    change (U (add (locals s 7) (W 1)) + Z.of_nat k <= 4611686018427387904).
    rewrite Nat2Z.inj_succ in B. pose proof (increment (locals s 7)). lia.
  - apply andb_true_iff in Good as [Clear End].
    destruct (seq_normal _ _ _ _ _ Run) as (u & First & Rest).
    exact (IHb _ _ End (unchanged_counters _ Clear _ _ _ Start First) Rest).
Qed.
Lemma outer k test c tail s :
  last_increment c = true -> clearStores tail = true ->
  (forall n u, Pair 13 1 7 u -> Scope n c u) ->
  Counting k s -> Scope k (Seq (While test c) tail) s.
Proof.
  intros Good Clean Next Start.
  split;[|intros;apply quiet_scope;exact Clean].
  exists Counting. split;[exact Start|]. split.
  - intros n u t Here _ Run. exact (advanced _ _ _ _ Good Here Run).
  - intros n u [Index [A B]] _. apply Next. split;[exact Index|]. split;[exact A|lia].
Qed.
Local Ltac assign_step :=
  let t := fresh "mid" in let H := fresh "Set" in let Eq := fresh "Eq" in
  split;[exact I|];intros t H;cbn [step evalE bind] in H;injection H as Eq;subst t.
Local Ltac header :=
  split;[exact I|];intros u Read;rewrite (AguaLPendingSliceDirect.loaded _ 4 _ _ Read);
  assign_step;assign_step.
Local Ltac through_pair a b :=
  let u := fresh "after" in let H := fresh "Fit" in
  intro H;apply (pass_pair _ 13%nat a b);[reflexivity|reflexivity|intro u|exact H].
Lemma entry k s :
  Budget k -> locals s 6 = W 0 -> locals s 7 = W 0 ->
  poolTier (poolTop (heap s)) = W 1 ->
  Scope k (body AguaCheckerSourceFn1089) s.
Proof.
  intros Clock Empty Clear High. cbn [body AguaCheckerSourceFn1089].
  header. assign_step. apply guard. intros _.
  split;[apply quiet_scope;vm_compute;reflexivity|]. intros t Run.
  apply outer;[vm_compute;reflexivity|reflexivity| |].
  - intros n v. through_pair (1%nat) (7%nat). through_pair (1%nat) (7%nat). through_pair (1%nat) (7%nat).
    intro Good. apply (inner _ 13%nat 1%nat 7%nat 6%nat);[reflexivity| | |exact Good].
    + intros j w. through_pair (6%nat) (7%nat). through_pair (6%nat) (7%nat).
      intro Bound. apply (pair_store _ 13%nat 6%nat 7%nat);[reflexivity|exact Bound].
    + intros r Bound. apply (pair_store _ 13%nat 1%nat 7%nat);[reflexivity|exact Bound].
  - refine (filled k _ t Clock _ _ _ Run);[exact Empty|exact Clear|].
    exact (AguaLPendingPoolLists.offset _ High).
Qed.
End AguaLPendingTempListScratchMultiply.
