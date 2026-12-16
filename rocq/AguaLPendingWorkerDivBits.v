(** The three div_step helpers only update the remainder slice.
    Their loop guards bound the store indices even when the initial
    counter is not known. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaPool AguaLArenaPromotionList AguaLArenaPoolPrefix AguaLReadOnlyCalls
  AguaLRuntimeSequenceControl AguaLPendingPoolLoop AguaLPendingPoolDivStep
  AguaLPendingWorkerLimbFill AguaLPendingWorkerLimbLoop
  AguaCheckerSourceProgram AguaCheckerSourcePart013.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaPool AguaLArenaPromotionList AguaLArenaPoolPrefix AguaLReadOnlyCalls
  AguaLRuntimeSequenceControl AguaLPendingPoolLoop AguaLPendingPoolDivStep.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerDivBits.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram run invoke exec W U.
Definition dest r i v := AguaLPendingWorkerLimbLoop.place r i v.
Definition fixed r := [Datatypes.S r;1%nat].
Definition Before r i c :=
  compatible r [Datatypes.S r;i] c = true /\ readOnlyCallsb reader c = true.
Definition Arm r i c :=
  compatible r (fixed r) c = true /\
  exists a v b, c = Seq a (Seq (dest r i v) b) /\ Before r i a /\ readOnlyCallsb reader b = true.
Definition Aligned base r s :=
  locals s r = W 1 /\ locals s (Datatypes.S r) = poolIndex base /\
  U (poolIndex base) + U (locals s 1) < 1099511627776.

Lemma direct base r i c k s sig t :
  poolTier base = W 1 -> Arm r i c -> Aligned base r s ->
  U (locals s i) < U (locals s 1) -> step P (exec P k) c s = Ok (sig,t) ->
  sig = Normal /\ Aligned base r t /\ PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intros Hot [Clean (a & v & b & Layout & [Front A] & B)] [Tier [Index Room]] Test Run.
  destruct (loop k r (fixed r) c s sig t Run Clean Tier) as [N [Loc _]].
  split;[exact N|]. split.
  - unfold Aligned. rewrite (Loc r (or_introl eq_refl)),
      (Loc (Datatypes.S r) (or_intror (or_introl eq_refl))),
      (Loc 1%nat (or_intror (or_intror (or_introl eq_refl)))).
    exact (conj Tier (conj Index Room)).
  - subst c.
    destruct (AguaLPendingWorkerLimbLoop.sequential _ _ _ _ _ _ Run) as (st & u & First & More).
    destruct (loop _ _ _ _ _ _ _ First Front Tier) as [Done [Keep _]].
    destruct (AguaLPendingWorkerLimbLoop.sequential _ _ _ _ _ _ (More Done))
      as (out & w & Cell & End).
    assert (Free : U (poolIndex base) + U (locals u i) < 1099511627776).
    { rewrite (Keep i (or_intror (or_intror (or_introl eq_refl)))). lia. }
    destruct (AguaLPendingWorkerLimbLoop.write k r i v u out w base Hot
      (eq_trans (Keep r (or_introl eq_refl)) Tier)
      (eq_trans (Keep (Datatypes.S r) (or_intror (or_introl eq_refl))) Index)
      Free Cell) as [Ready Agree].
    rewrite (AguaLPendingWorkerLimbLoop.unchanged _ _ _ _ _ B (End Ready)).
    rewrite (AguaLPendingWorkerLimbLoop.unchanged _ _ _ _ _ A First) in Agree. exact Agree.
Qed.

Definition Sweep r i c :=
  exists work, c = While (Compare Ult (Var i) (Var 1)) work /\ Arm r i work.
Lemma sweep_return base k r i c j s sig t :
  Sweep r i c -> poolTier base = W 1 -> Aligned base r s ->
  step P (exec P k) (Seq c (Return [Var j])) s = Ok (sig,t) ->
  PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intros (work & Layout & Form) Tier Ready Body. subst c.
  destruct (AguaLPendingWorkerLimbLoop.sequential _ _ _ _ _ _ Body) as (st & u & Run & End).
  rewrite <- exec_unroll in Run.
  destruct (AguaLPendingWorkerLimbFill.scan base i 1 work (Aligned base r)
    (fun k s sig t => direct base r i work k s sig t Tier Form) _ _ _ _ Ready Run)
    as (Done & _ & _ & Agree).
  specialize (End Done). cbn [step evalArgs evalE bind] in End.
  injection End as _ Final. subst t. exact Agree.
Qed.

Definition Paired c :=
  exists a b v tail, c = While (Compare Ult (Var 4) (Var 1))
    (Seq a (Seq b (Seq (dest 8 4 v) tail))) /\ Arm 8 4 (Seq (Seq a b) (Seq (dest 8 4 v) tail)).
Lemma pair_add : Paired (sweep AguaCheckerSourceFn0425).
Proof.
  do 4 eexists. split;[reflexivity|]. split;[reflexivity|].
  do 3 eexists. split;[reflexivity|]. repeat split;reflexivity.
Qed.
Lemma pair_sub : Paired (sweep AguaCheckerSourceFn0440).
Proof.
  do 4 eexists. split;[reflexivity|]. split;[reflexivity|].
  do 3 eexists. split;[reflexivity|]. repeat split;reflexivity.
Qed.
Lemma single_shift : Sweep 6 3 shlLoop.
Proof.
  eexists. split;[reflexivity|]. split;[reflexivity|].
  do 3 eexists. split;[reflexivity|]. repeat split;reflexivity.
Qed.
Lemma limbs k f a b c d m vs t chunk :
  lookup P f = Some (FunDecl 4 10 (limbBody chunk)) ->
  Paired chunk -> poolTier a = W 1 -> U (poolIndex a) + U b < 1099511627776 ->
  run P k f [a;b;c;d] m = Ok (vs,t) -> PoolPrefixAgree m t a.
Proof.
  intros Code (x & y & v & tail & Layout & Form) Tier Fits Call.
  destruct (opened _ _ _ _ _ _ _ Code Call) as (j & st & u & Body & Last). subst t.
  cbn [body limbBody step evalE bind] in Body.
  set (s := setLoc (setLoc (State m (localsInit [a;b;c;d])) 8 (poolTier a)) 9 (poolIndex a)).
  change (step P (exec P j) (Seq chunk (Return [Var 5])) s = Ok (st,u)) in Body.
  destruct (AguaLPendingWorkerLimbLoop.sequential _ _ _ _ _ _ Body) as (out & w & Run & End).
  rewrite Layout,<- exec_unroll in Run.
  assert (Each : forall k' p r h, Aligned a 8 p -> U (locals p 4) < U (locals p 1) ->
    step P (exec P k') (Seq x (Seq y (Seq (dest 8 4 v) tail))) p = Ok (r,h) ->
    r = Normal /\ Aligned a 8 h /\ PoolPrefixAgree (heap p) (heap h) a).
  { intros k' p r h Ready Guard Step. rewrite <- runtime_sequence_associate in Step.
    exact (direct _ _ _ _ _ _ _ _ Tier Form Ready Guard Step). }
  destruct (AguaLPendingWorkerLimbFill.scan a 4 1
    (Seq x (Seq y (Seq (dest 8 4 v) tail))) (Aligned a 8)
    Each (Datatypes.S j) s out w (conj Tier (conj eq_refl Fits)) Run)
    as (Done & _ & _ & Agree).
  specialize (End Done). cbn [step evalArgs evalE bind] in End.
  injection End as _ Final. subst u. exact Agree.
Qed.

Lemma shifted k a b c m vs t :
  poolTier a = W 1 -> U (poolIndex a) + U b < 1099511627776 ->
  run P k "div_shl1" [a;b;c] m = Ok (vs,t) -> PoolPrefixAgree m t a.
Proof.
  intros Tier Fits Call.
  destruct (opened _ _ _ _ _ _ _ shl_code Call) as (j & st & u & Body & Last). subst t.
  cbn [body shlBody step evalE bind] in Body.
  exact (sweep_return a j 6 3 shlLoop 4
    (setLoc (setLoc (setLoc (State m (localsInit [a;b;c])) 6 (poolTier a)) 7 (poolIndex a)) 4 c)
    st u single_shift Tier (conj Tier (conj eq_refl Fits)) Body).
Qed.

Local Ltac reduce_calls H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl] in H.
Theorem bit k a b c d v m vs t :
  poolTier a = W 1 -> U (poolIndex a) + U b < 1099511627776 ->
  run P k "div_step" [a;b;c;d;v] m = Ok (vs,t) -> PoolPrefixAgree m t a.
Proof.
  intros Tier Room Call.
  destruct (opened _ _ _ _ _ _ _ step_code Call) as (j & st & u & Body & Last). subst t.
  cbn [body AguaCheckerSourceFn0439] in Body. reduce_calls Body.
  rewrite invoke_from_run in Body. reduce_calls Body.
  destruct (run P j "div_shl1" [a;b;v] m) as [[ws m1]|err] eqn:Shift;
    reduce_calls Body; [|discriminate].
  rewrite invoke_from_run in Body. reduce_calls Body.
  destruct (run P j "div_sub" [a;b;c;d] m1) as [[ys m2]|err] eqn:Sub;
    reduce_calls Body; [|discriminate].
  pose proof (pool_prefix_transitive _ _ _ _ (shifted _ _ _ _ _ _ _ Tier Room Shift)
    (limbs _ _ _ _ _ _ _ _ _ _ sub_code pair_sub Tier Room Sub)) as Both.
  destruct (X64Words.eqb (hd (W 0) ys) (W 0)); cbn [negb] in Body; reduce_calls Body.
  - injection Body as _ End. subst u. exact Both.
  - rewrite invoke_from_run in Body. reduce_calls Body.
    destruct (run P j "div_add" [a;b;c;d] m2) as [[zs m3]|err] eqn:Add;
      reduce_calls Body; [|discriminate].
    injection Body as _ End. subst u.
    exact (pool_prefix_transitive _ _ _ _ Both
      (limbs _ _ _ _ _ _ _ _ _ _ add_code pair_add Tier Room Add)).
Qed.
End AguaLPendingWorkerDivBits.
