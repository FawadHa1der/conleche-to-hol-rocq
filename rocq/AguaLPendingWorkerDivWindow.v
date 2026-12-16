(** The division helpers operate at the upper end of the quotient
    reservation. The bit loop preserves the descending quotient pointer
    and the increasing limb counter. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPromotionList AguaLArenaPoolPrefix
  AguaLPendingScratchPool AguaLPendingPoolLoop AguaLPendingWorkerDivBits
  AguaLPendingWorkerLimbFill AguaLPendingWorkerLimbMac AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPromotionList AguaLArenaPoolPrefix
  AguaLPendingScratchPool AguaLPendingWorkerLimbFill.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerDivWindow.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram run invoke exec W U add sub set64 bound.

Definition Fits base n p := poolTier base = W 1 /\
  U (poolIndex base) + U n + U p < 1099511627776.
Definition Registers base n p s :=
  locals s 14 = W 1 /\ locals s 15 = poolIndex base /\
  locals s 4 = base /\ locals s 1 = n /\ locals s 5 = p /\ locals s 6 = add base n.

Lemma slice base n p : Fits base n p ->
  poolTier (add base n) = W 1 /\
  U (poolIndex (add base n)) + U p < 1099511627776 /\
  U (add base n) = U base + U n.
Proof.
  intros [Tier Space]. pose proof (U_range p).
  assert (Room : U (poolIndex base) + U n < 1099511627776) by lia.
  rewrite (pool_slice_tier _ _ Room),(pool_slice_index _ _ Room),
    (pool_slice_add_unsigned _ _ Room),(AguaLPendingWorkerLimbFill.plus _ _ Room).
  exact (conj Tier (conj Space eq_refl)).
Qed.

Definition padding := cycle 10 5
  (Seq (AguaLPendingWorkerLimbMac.write 14 1 10 (Const (W 0))) (inc 10)).
Definition Init base n p s := Registers base n p s /\ Upper (heap s) /\ locals s 7 = W 0.
Lemma pad_step base n p k s sig t :
  Fits base n p -> Init base n p s -> U (locals s 10) < U (locals s 5) ->
  step P (exec P k)
    (Seq (AguaLPendingWorkerLimbMac.write 14 1 10 (Const (W 0))) (inc 10)) s = Ok (sig,t) ->
  sig = Normal /\ Init base n p t /\ PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intros [Hot Space] [Regs [Small Zero]] Guard Run.
  destruct Regs as (Tier & Index & Start & First & Width & Address).
  assert (Safe : AguaLPendingWorkerLimbMac.Column base 14 1 10 s).
  { split; [exact (conj Tier (conj Index Small))|]. rewrite First. rewrite Width in Guard. lia. }
  destruct (AguaLPendingPoolLoop.loop k 14 [15%nat;4%nat;1%nat;5%nat;6%nat;7%nat] _
    _ _ _ Run eq_refl Tier) as [N (Loc & _ & Cap & _)].
  cbn [step] in Run. destruct (bind_ok Run) as [[st u] [Cell More]].
  destruct (AguaLPendingWorkerLimbMac.store_two base 14 1 10 (Const (W 0)) k s st u Hot Safe Cell)
    as [Done [Agree _]]. subst st.
  cbn [inc step evalE bind] in More. injection More as Signal Last. subst t.
  split;[exact N|]. split; [|exact Agree].
  split.
  - unfold Registers.
    rewrite (Loc 14%nat ltac:(cbn;auto)),(Loc 15%nat ltac:(cbn;auto)),
      (Loc 4%nat ltac:(cbn;auto)),(Loc 1%nat ltac:(cbn;auto 6)),
      (Loc 5%nat ltac:(cbn;auto 7)),(Loc 6%nat ltac:(cbn;auto 8)).
    exact (conj Tier (conj Index (conj Start (conj First (conj Width Address))))).
  - split; [|rewrite (Loc 7%nat ltac:(cbn;auto 9));exact Zero].
    unfold Upper. unfold capacity in Cap. rewrite Cap. exact Small.
Qed.

Theorem pad base n p k s sig t :
  Fits base n p -> Init base n p s ->
  step P (exec P k) padding s = Ok (sig,t) ->
  sig = Normal /\ Init base n p t /\ PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intros Space Start Run. rewrite <- exec_unroll in Run.
  destruct (scan base 10 5 _ (Init base n p)
    (fun k s sig t => pad_step base n p k s sig t Space) _ _ _ _ Start Run)
    as (Done & After & _ & Agree). exact (conj Done (conj After Agree)).
Qed.

Definition bitBody bit digit :=
  Seq (Assign 10 (Binary BSub (Var 10) (Const (W 1))))
   (Seq (Call [11%nat] "div_step" [Var 6;Var 5;Var 2;Var 3;bit]) (Assign 9 digit)).
Definition bits bit digit := While (Compare Ult (Const (W 0)) (Var 10)) (bitBody bit digit).

Lemma bit_step base n p bit digit k s sig t :
  Fits base n p -> Registers base n p s ->
  step P (exec P k) (bitBody bit digit) s = Ok (sig,t) ->
  sig = Normal /\ Registers base n p t /\ locals t 7 = locals s 7 /\
  locals t 13 = locals s 13 /\ PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intros Space Regs Run. destruct (slice _ _ _ Space) as [Tier [Room End]].
  cbn [bitBody step evalArgs evalE bind] in Run.
  lazymatch type of Run with context [evalE bit ?u] => destruct (evalE bit u) as [v|err] end;
    cbn [bind] in Run; [|discriminate].
  rewrite invoke_from_run in Run. cbn [heap setLoc locals Nat.eqb bind] in Run.
  destruct (run P k "div_step" [locals s 6;locals s 5;locals s 2;locals s 3;v] (heap s))
    as [[ws m]|err] eqn:Call; cbn [step bind] in Run; [|discriminate].
  lazymatch type of Run with context [evalE digit ?u] => destruct (evalE digit u) as [x|err] end;
    cbn [bind] in Run; [|discriminate].
  injection Run as Done Last. subst sig t.
  split;[reflexivity|]. split;[exact Regs|]. split;[reflexivity|]. split;[reflexivity|].
  destruct Regs as (_ & _ & _ & _ & Width & Address). rewrite Width,Address in Call.
  pose proof (AguaLPendingWorkerDivBits.bit _ _ _ _ _ _ _ _ _ Tier Room Call) as Agree.
  intros i Before. apply Agree. rewrite End. pose proof (U_range n). lia.
Qed.

Local Opaque bitBody.
Theorem inner base n p bit digit fuel s sig t :
  Fits base n p -> Registers base n p s ->
  exec P fuel (bits bit digit) s = Ok (sig,t) ->
  sig = Normal /\ Registers base n p t /\ locals t 7 = locals s 7 /\
  locals t 13 = locals s 13 /\ PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intro Space. revert s sig t. induction fuel as [|k IH]; intros s sig t Start Run;
    [rewrite exec_zero in Run;discriminate|].
  rewrite exec_unroll in Run. cbn [bits step evalC evalCmp evalE bind] in Run.
  destruct (U (W 0) <? U (locals s 10)); cbn [bind] in Run.
  - destruct (bind_ok Run) as [[r u] [Body Tail]].
    destruct (bit_step _ _ _ _ _ _ _ _ _ Space Start Body)
      as (N & Ready & I & J & First). subst r.
    destruct (IH u sig t Ready Tail) as (Done & End & X & Y & Last).
    exact (conj Done (conj End (conj (eq_trans X I) (conj (eq_trans Y J)
      (pool_prefix_transitive _ _ _ _ First Last))))).
  - injection Run as Done Last. subst sig t.
    exact (conj eq_refl (conj Start (conj eq_refl (conj eq_refl (pool_prefix_reflexive _ _))))).
Qed.
End AguaLPendingWorkerDivWindow.
