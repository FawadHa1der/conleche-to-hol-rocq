(** The checked limb loops and their optional carry preserve all reads
    before the original top. The published cursor advances by exactly
    the returned length, including the zero-length borrow path. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaSlots AguaLArenaMemory AguaLArenaSchemaArrays AguaLArenaPool
  AguaLArenaPoolAddress AguaLArenaPoolPrefix AguaLFrontIdGet AguaLEnvPromoteCv
  AguaLPendingScratchPool AguaLPendingPoolLoop AguaLPendingPoolTrim AguaLPendingPoolMul
  AguaLPendingPoolAdd AguaLPendingWorkerPoolPrefix AguaLPendingWorkerLimbLoop
  AguaCheckerSourceProgram AguaCheckerSourcePart032 AguaCheckerSourcePart033
  AguaCheckerSourcePart034 AguaCheckerSourcePart035.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaSlots AguaLArenaMemory AguaLArenaSchemaArrays AguaLArenaPool
  AguaLArenaPoolAddress AguaLArenaPoolPrefix AguaLFrontIdGet AguaLPendingScratchPool
  AguaLPendingPoolAdd AguaLPendingWorkerLimbLoop.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerLimb.
Local Notation P := AguaCheckerSourceProgram.

Definition Shape op name :=
  exists fd test c, lookup P name = Some fd /\
    body fd = reserve op test (iter c) /\ Round (register op) c.
Local Ltac shape fd :=
  exists fd; do 2 eexists; split; [reflexivity|]; split; [reflexivity|];
  split; [reflexivity|]; do 4 eexists; split; [reflexivity|]; repeat split; reflexivity.
Lemma addition : Shape Sum "nat_add".
Proof. shape AguaCheckerSourceFn1054. Qed.
Lemma subtraction : Shape Difference "nat_sub".
Proof. shape AguaCheckerSourceFn1118. Qed.
Lemma conjunction : Shape Logic "nat_land".
Proof. shape AguaCheckerSourceFn1080. Qed.
Lemma disjunction : Shape Logic "nat_lor".
Proof. shape AguaCheckerSourceFn1085. Qed.
Lemma exclusive : Shape Logic "nat_xor".
Proof. shape AguaCheckerSourceFn1124. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run ld64 W U add sub set64 len64 bound X64Words.eqb.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl negb] in H.

Definition Result m vs t :=
  PoolPrefixAgree m t (poolTop m) /\ U (poolTop t) = U (poolTop m) + U (hd (W 0) vs).

Lemma release m n :
  U (poolIndex (poolTop m)) + U n < 1099511627776 ->
  bound (W 0) (words m (tier0 1)) = true ->
  Result m [n] (set64 m (tier0 1) (W 0) (add (poolTop m) n)).
Proof.
  intros Room Slot. split; [exact (AguaLPendingWorkerPoolPrefix.publish _ _ _)|].
  assert (Top : poolTop (set64 m (tier0 1) (W 0) (add (poolTop m) n)) = add (poolTop m) n).
  { unfold poolTop. rewrite read_word_set64,tier_eq_refl,X64Words.eqb_refl,Slot. reflexivity. }
  rewrite Top. exact (pool_slice_add_unsigned _ _ Room).
Qed.

Lemma finish_exact op k s sig t :
  locals s 4 = poolTop (heap s) ->
  U (poolIndex (poolTop (heap s))) + U (width op (locals s 5)) < 1099511627776 ->
  step P (exec P k) (finish op) s = Ok (sig,t) ->
  Result (heap s) (retVal sig) (heap t).
Proof.
  intros Base Fits Run. destruct op; cbn [width] in Fits.
  - unfold finish,publish in Run. reduce_body Run.
    destruct (invoke P (exec P k) "nat_trim" [locals s 4;evalBin BAdd (locals s 5) (W 1)] s)
      as [[vs mid]|err] eqn:Trim; reduce_body Run; [|discriminate].
    destruct (AguaLPendingPoolTrim.trim _ _ _ _ _ _ Trim) as [Same Short]. subst mid.
    change (U (hd (W 0) vs) <= U (add (locals s 5) (W 1))) in Short.
    destruct (bound (W 0) (words (heap s) (tier0 1))) eqn:Slot; reduce_body Run; [|discriminate].
    injection Run as Signal Done. subst sig t. cbn [retVal heap setHeap setLoc]. rewrite Base.
    apply (release (heap s) (hd (W 0) vs)); [lia|exact Slot].
  - unfold finish,publish in Run. reduce_body Run.
    destruct (X64Words.eqb (locals s 7) (W 0)); reduce_body Run.
    + destruct (invoke P (exec P k) "nat_trim" [locals s 4;locals s 5] s)
        as [[vs mid]|err] eqn:Trim; reduce_body Run; [|discriminate].
      destruct (AguaLPendingPoolTrim.trim _ _ _ _ _ _ Trim) as [Same Short]. subst mid.
      destruct (bound (W 0) (words (heap s) (tier0 1))) eqn:Slot; reduce_body Run; [|discriminate].
      injection Run as Signal Done. subst sig t. cbn [retVal heap setHeap setLoc]. rewrite Base.
      apply (release (heap s) (hd (W 0) vs)); [lia|exact Slot].
    + destruct (bound (W 0) (words (heap s) (tier0 1))) eqn:Slot; reduce_body Run; [|discriminate].
      injection Run as Signal Done. subst sig t. cbn [retVal heap setHeap setLoc]. rewrite Base.
      apply (release (heap s) (W 0)); [rewrite zero_unsigned;pose proof (U_range (locals s 5));lia|exact Slot].
  - change (step P (exec P k) AguaLPendingPoolMul.finish s = Ok (sig,t)) in Run.
    unfold AguaLPendingPoolMul.finish in Run. reduce_body Run.
    destruct (invoke P (exec P k) "nat_trim" [locals s 4;locals s 5] s)
      as [[vs mid]|err] eqn:Trim; reduce_body Run; [|discriminate].
    destruct (AguaLPendingPoolTrim.trim _ _ _ _ _ _ Trim) as [Same Short]. subst mid.
    destruct (bound (W 0) (words (heap s) (tier0 1))) eqn:Slot; reduce_body Run; [|discriminate].
    injection Run as Signal Done. subst sig t. cbn [retVal heap setHeap setLoc]. rewrite Base.
    apply (release (heap s) (hd (W 0) vs)); [lia|exact Slot].
Qed.

Lemma append m mid t vs :
  PoolPrefixAgree m mid (poolTop m) -> poolTop mid = poolTop m ->
  Result mid vs t -> Result m vs t.
Proof.
  intros First Top [Second Next]. rewrite Top in Second,Next.
  exact (conj (pool_prefix_transitive _ _ _ _ First Second) Next).
Qed.

Lemma rest op k s sig t :
  locals s 4 = poolTop (heap s) ->
  locals s (register op) = W 1 -> poolTier (poolTop (heap s)) = W 1 ->
  locals s (Datatypes.S (register op)) = poolIndex (poolTop (heap s)) ->
  U (poolIndex (poolTop (heap s))) + U (locals s 5) < 1099511627776 ->
  U (poolIndex (poolTop (heap s))) + U (width op (locals s 5)) < 1099511627776 ->
  step P (exec P k)
    (match op with Sum => Seq carry (finish Sum) | _ => finish op end) s = Ok (sig,t) ->
  Result (heap s) (retVal sig) (heap t).
Proof.
  intros Base Tier Hot Index Room Fits Run. destruct op;
    [|exact (finish_exact Difference _ _ _ _ Base Fits Run)
     |exact (finish_exact Logic _ _ _ _ Base Fits Run)].
  destruct (sequential k carry (finish Sum) s sig t Run) as (out & u & Store & Tail).
  destruct (write k 10 5 (Var 7) s out u _ Hot Tier Index Room Store) as [Done Agree].
  destruct (AguaLPendingPoolLoop.loop k 10 [4%nat;5%nat] carry s out u Store eq_refl Tier)
    as [_ [Loc [Top _]]].
  apply (append _ _ _ _ Agree Top). apply (finish_exact Sum k u sig t); [| |exact (Tail Done)].
  - rewrite (Loc 4%nat (or_intror (or_introl eq_refl))),Top. exact Base.
  - rewrite (Loc 5%nat (or_intror (or_intror (or_introl eq_refl)))),Top. exact Fits.
Qed.

Lemma calculate_exact op c k s sig t :
  Round (register op) c ->
  locals s 4 = poolTop (heap s) ->
  locals s (register op) = W 1 -> poolTier (poolTop (heap s)) = W 1 ->
  locals s (Datatypes.S (register op)) = poolIndex (poolTop (heap s)) ->
  U (poolIndex (poolTop (heap s))) + U (locals s 5) < 1099511627776 ->
  U (poolIndex (poolTop (heap s))) + U (width op (locals s 5)) < 1099511627776 ->
  step P (exec P k) (calculate op (iter c)) s = Ok (sig,t) ->
  Result (heap s) (retVal sig) (heap t).
Proof.
  intros Form Base Tier Hot Index Room Fits Run.
  assert (Layout : calculate op (iter c) =
    Seq (iter c) (match op with Sum => Seq carry (finish Sum) | _ => finish op end))
    by (destruct op;reflexivity).
  rewrite Layout in Run. destruct (sequential _ _ _ _ _ _ Run) as (out & mid & Loop & Tail).
  destruct (AguaLPendingPoolLoop.loop k (register op) (regs (register op)) (iter c)
    s out mid Loop (proj1 Form) Tier) as [N [Loc [Top _]]].
  rewrite <- exec_unroll in Loop.
  pose proof (iterations _ _ _ _ _ _ _ Form Hot Tier Index Room Loop) as Agree.
  pose proof (Loc 4%nat (or_intror (or_introl eq_refl))) as A.
  pose proof (Loc 5%nat (or_intror (or_intror (or_introl eq_refl)))) as B.
  pose proof (Loc (Datatypes.S (register op))
    (or_intror (or_intror (or_intror (or_introl eq_refl))))) as C.
  apply (append _ _ _ _ Agree Top).
  apply (rest op k mid sig t); [| | | | | |exact (Tail N)].
  - rewrite A,Top. exact Base.
  - rewrite (Loc (register op) (or_introl eq_refl)). exact Tier.
  - rewrite Top. exact Hot.
  - rewrite C,Top. exact Index.
  - rewrite B,Top. exact Room.
  - rewrite B,Top. exact Fits.
Qed.

Local Opaque calculate.
Lemma checked op c k s sig t :
  Round (register op) c ->
  locals s 4 = poolTop (heap s) ->
  locals s (register op) = poolTier (poolTop (heap s)) ->
  locals s (Datatypes.S (register op)) = poolIndex (poolTop (heap s)) ->
  step P (exec P k) (check op (iter c)) s = Ok (sig,t) ->
  Upper (heap s) -> High (heap s) -> Result (heap s) (retVal sig) (heap t).
Proof.
  intros Clean Base Tier Index Run Small Hot. unfold check in Run.
  cbn [step evalC evalE bind] in Run. rewrite Tier,Index in Run.
  destruct (evalCmp (guardCmp op)
    (evalBin BSub (len64 (heap s) (tierA 0 (poolTier (poolTop (heap s)))))
      (poolIndex (poolTop (heap s)))) (locals s 5)) eqn:Guard;
    cbn [step evalE bind] in Run; [discriminate|].
  pose proof (AguaLPendingPoolAdd.fit op _ _ Small Hot Guard) as Fits.
  change (capacity (heap s) < 1099511627776) in Small.
  assert (Len : U (locals s 5) <= U (width op (locals s 5))).
  { destruct op; [|apply Z.le_refl|apply Z.le_refl].
    cbn [guardCmp evalCmp] in Guard. apply Z.leb_gt in Guard.
    cbn [width]. rewrite add_unsigned,one_unsigned,Z.mod_small;
      pose proof (U_range (locals s 5)); pose proof (U_range
        (evalBin BSub (len64 (heap s) (tierA 0 (poolTier (poolTop (heap s)))))
          (poolIndex (poolTop (heap s)))));lia. }
  exact (calculate_exact op c k s sig t Clean Base (eq_trans Tier (proj1 Hot)) (proj1 Hot)
    Index ltac:(lia) ltac:(lia) Run).
Qed.

Local Opaque check.
Theorem binary op name k a b c d m vs t : Shape op name ->
  run P k name [a;b;c;d] m = Ok (vs,t) -> Upper m -> High m ->
  PoolPrefixAgree m t (poolTop m) /\ U (poolTop t) = U (poolTop m) + U (hd (W 0) vs).
Proof.
  intros (fd & test & work & Code & Layout & Clean) Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ Code (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Values & Last). destruct k as [|k]; [rewrite exec_zero in Body;discriminate|].
  injection Last as Eq. subst t vs. rewrite Layout,exec_unroll in Body.
  unfold reserve in Body. destruct op; cbn [register] in Body; reduce_body Body.
  all: destruct (ld64 m (tier0 1) (W 0)) as [base|err] eqn:Read; reduce_body Body; [|discriminate].
  all: pose proof (front_id_ld64 _ _ _ _ Read) as Top; change (poolTop m = base) in Top; subst base.
  all: lazymatch type of Body with
  | context [evalC ?cond ?st] =>
    destruct (evalC cond st) as [[|]|err]; reduce_body Body; [| |discriminate]
  end.
  all: lazymatch type of Body with
  | step _ _ (check ?kind (iter ?task)) ?st = _ =>
    exact (checked kind task k st sig last Clean eq_refl eq_refl eq_refl Body)
  end.
Qed.
End AguaLPendingWorkerLimb.
