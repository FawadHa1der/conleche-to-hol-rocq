(** The quotient loop walks backward from top plus the limb
    count. The unsigned value of local 13 plus iteration count is
    constant, so subtracting one and then local 4 cannot wrap. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount
  AguaLPendingSliceCopies AguaLPendingSliceDirect AguaCheckerSourceProgram AguaLPendingTempListScratchPosition
  AguaLPendingPoolDivLoops AguaLPendingPoolDiv AguaLPendingSliceSingle
  AguaCheckerSourcePart033.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount
  AguaLPendingTempListScratchPosition.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListScratchQuotient.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U add sub exec invoke set64.
Definition Reverse s :=
  locals s 4 = poolTop (heap s) /\
  locals s 15 = poolIndex (poolTop (heap s)) /\
  U (locals s 1) < 1099511627776 /\
  U (locals s 13) + U (locals s 7) = U (locals s 4) + U (locals s 1).
Definition regs := [4%nat;15%nat;1%nat;13%nat;7%nat].
Lemma steady_reverse c : protected regs c = true -> Keeps Reverse c.
Proof.
  intros Yes k s t Start Run. destruct (transfer _ _ _ _ _ Yes Run) as [Loc [Top _]].
  unfold Reverse. rewrite Top,(Loc 4%nat ltac:(unfold regs;cbn;auto)),
    (Loc 15%nat ltac:(unfold regs;cbn;auto)),(Loc 1%nat ltac:(unfold regs;cbn;auto)),
    (Loc 13%nat ltac:(unfold regs;cbn;auto 7)),(Loc 7%nat ltac:(unfold regs;cbn;auto 7)).
  exact Start.
Qed.
Definition test := Compare Ult (Var 7) (Var 1).
Definition dec := Assign 13 (Binary BSub (Var 13) (Const (W 1))).
Definition inc := Assign 7 (Binary BAdd (Var 7) (Const (W 1))).
Definition Decreased s :=
  locals s 4 = poolTop (heap s) /\
  locals s 15 = poolIndex (poolTop (heap s)) /\
  U (locals s 1) < 1099511627776 /\
  U (locals s 7) < U (locals s 1) /\
  U (locals s 13) + 1 + U (locals s 7) = U (locals s 4) + U (locals s 1).
Lemma steady_decreased c : protected regs c = true -> Keeps Decreased c.
Proof.
  intros Yes k s t Start Run. destruct (transfer _ _ _ _ _ Yes Run) as [Loc [Top _]].
  unfold Decreased. rewrite Top,(Loc 4%nat ltac:(unfold regs;cbn;auto)),
    (Loc 15%nat ltac:(unfold regs;cbn;auto)),(Loc 1%nat ltac:(unfold regs;cbn;auto)),
    (Loc 13%nat ltac:(unfold regs;cbn;auto 7)),(Loc 7%nat ltac:(unfold regs;cbn;auto 7)).
  exact Start.
Qed.
Lemma lower k s t :
  Reverse s -> U (locals s 7) < U (locals s 1) ->
  step P (exec P k) dec s = Ok (Normal,t) -> Decreased t.
Proof.
  intros [Top [Base [Max Eq]]] Lt Run. cbn [dec step evalE bind] in Run.
  injection Run as End. subst t. split;[exact Top|]. split;[exact Base|].
  split;[exact Max|]. split;[exact Lt|].
  change (U (sub (locals s 13) (W 1)) + 1 + U (locals s 7) = U (locals s 4) + U (locals s 1)).
  pose proof (U_range (locals s 4)). pose proof (U_range (locals s 13)).
  rewrite sub_unsigned,one_unsigned,Z.mod_small by lia. lia.
Qed.
Lemma upper k s t :
  Decreased s -> step P (exec P k) inc s = Ok (Normal,t) -> Reverse t.
Proof.
  intros [Top [Base [Max [Lt Eq]]]] Run. cbn [inc step evalE bind] in Run.
  injection Run as End. subst t. split;[exact Top|]. split;[exact Base|]. split;[exact Max|].
  change (U (locals s 13) + U (add (locals s 7) (W 1)) = U (locals s 4) + U (locals s 1)).
  pose proof (U_range (locals s 7)).
  rewrite add_unsigned,one_unsigned,Z.mod_small by (unfold wordModulus;lia). lia.
Qed.
Definition quotient := St64T 0 (Var 14)
  (Binary BAdd (Var 15) (Binary BSub (Var 13) (Var 4))) (Var 9).
Lemma cell k s : Decreased s -> Scope k quotient s.
Proof.
  intros [Top [Base [Max [Lt Eq]]]] _ x Eval.
  change (Ok (add (locals s 15) (sub (locals s 13) (locals s 4))) = Ok x) in Eval.
  injection Eval as End. subst x. rewrite Base.
  apply monotone;[exact (proj2 (pool_index_bound _))|].
  pose proof (U_range (locals s 7)). pose proof (U_range (locals s 13)).
  pose proof (U_range (locals s 4)). rewrite sub_unsigned,Z.mod_small by lia. lia.
Qed.
Lemma group_scope k a b c s :
  Scope k (Seq (Seq a b) c) s -> Scope k (Seq a (Seq b c)) s.
Proof.
  intros [[A B] C]. split;[exact A|]. intros t Left. split;[exact (B t Left)|].
  intros u Right. apply C. exact (normal_seq _ _ _ _ _ _ Left Right).
Qed.
Lemma body_scope k a b s :
  protected regs a = true -> clearStores a = true ->
  protected regs b = true -> clearStores b = true ->
  Reverse s -> evalC test s = Ok true ->
  Scope k (Seq a (Seq dec (Seq b (Seq quotient inc)))) s.
Proof.
  intros A ClearA B ClearB Start Test. split;[apply quiet_scope;exact ClearA|].
  intros u Left. split;[exact I|]. intros v Down.
  pose proof (steady_reverse _ A _ _ _ Start Left) as Before.
  assert (Lt : U (locals u 7) < U (locals u 1)).
  { destruct (transfer _ _ _ _ _ A Left) as [Loc _].
    rewrite (Loc 7%nat ltac:(unfold regs;cbn;auto 7)),(Loc 1%nat ltac:(unfold regs;cbn;auto)).
    exact (tested _ _ _ Test). }
  pose proof (lower _ _ _ Before Lt Down) as Now.
  split;[apply quiet_scope;exact ClearB|]. intros w Work.
  split;[exact (cell _ _ (steady_decreased _ B _ _ _ Now Work))|intros;exact I].
Qed.
Lemma body_step k a b s t :
  protected regs a = true -> protected regs b = true ->
  Reverse s -> evalC test s = Ok true ->
  step P (exec P k) (Seq a (Seq dec (Seq b (Seq quotient inc)))) s = Ok (Normal,t) ->
  Reverse t.
Proof.
  intros A B Start Test Run.
  destruct (seq_normal _ _ _ _ _ Run) as (u & Left & Next).
  destruct (seq_normal _ _ _ _ _ Next) as (v & Down & Then).
  destruct (seq_normal _ _ _ _ _ Then) as (w & Work & Last).
  destruct (seq_normal _ _ _ _ _ Last) as (z & Write & Up).
  assert (Lt : U (locals u 7) < U (locals u 1)).
  { destruct (transfer _ _ _ _ _ A Left) as [Loc _].
    rewrite (Loc 7%nat ltac:(unfold regs;cbn;auto 7)),(Loc 1%nat ltac:(unfold regs;cbn;auto)).
    exact (tested _ _ _ Test). }
  pose proof (lower _ _ _ (steady_reverse _ A _ _ _ Start Left) Lt Down) as Now.
  exact (upper _ _ _ (steady_decreased quotient eq_refl _ _ _
    (steady_decreased _ B _ _ _ Now Work) Write) Up).
Qed.
End AguaLPendingTempListScratchQuotient.
