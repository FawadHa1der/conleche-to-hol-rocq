(** In nat_mul, the requested length is the actual machine sum of the
    two argument lengths. Only the checked available room and the trim
    result matter for the cursor, even when the sum wrapped. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaPool AguaLFrontIdGet AguaLEnvPromoteCv AguaLRuntimeSequenceControl
  AguaLPendingScratchPool AguaLPendingPoolLists AguaLPendingPoolLoop AguaLPendingPoolTrim
  AguaCheckerSourceProgram AguaCheckerSourcePart034.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaPool AguaLFrontIdGet AguaLRuntimeSequenceControl AguaLPendingScratchPool.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPoolMul.
Local Notation P := AguaCheckerSourceProgram.

Definition reserve tail :=
  Seq (Assign 4 (Ld64 1 (Const (W 0))))
  (Seq (Assign 12 (Binary BShr (Var 4) (Const (W 40))))
  (Seq (Assign 13 (Binary BSub (Var 4)
    (Binary BShl (Binary BShr (Var 4) (Const (W 40))) (Const (W 40)))))
  (Seq (Assign 5 (Binary BAdd (Var 1) (Var 3)))
  (Seq (Ite (Compare Ult (Binary BSub (Len64T 0 (Var 12)) (Var 13)) (Var 5))
    (Stop (Const (W 0))) Skip) tail)))).
Definition finish :=
  Seq (Call [5%nat] "nat_trim" [Var 4;Var 5])
    (Seq (St64 1 (Const (W 0)) (Binary BAdd (Var 4) (Var 5))) (Return [Var 5])).
Definition multiply a b := Seq a (Seq b finish).

Lemma code : lookup P "nat_mul" = Some AguaCheckerSourceFn1089.
Proof. reflexivity. Qed.
Lemma layout : exists a b,
  body AguaCheckerSourceFn1089 = reserve (multiply a b) /\
  AguaLPendingPoolLoop.compatible 12 [4%nat;5%nat] (Seq a b) = true.
Proof.
  cbn [body AguaCheckerSourceFn1089]. unfold reserve,multiply,finish.
  do 2 eexists. split;reflexivity.
Qed.

Lemma room m n : Upper m -> High m ->
  U n <= U (sub (len64 m (tierA 0 (poolTier (poolTop m)))) (poolIndex (poolTop m))) ->
  U (poolIndex (poolTop m)) + U n <= capacity m.
Proof.
  intros Small Hot Guard.
  apply (AguaLPendingPoolLists.fit _ _ _ Small (proj1 Hot)); [|exact Guard].
  rewrite (proj1 Hot). unfold len64. rewrite U_W,Z.mod_small; [exact (proj2 Hot)|].
  change (0 <= capacity m < wordModulus).
  change (capacity m < 1099511627776) in Small.
  split; [unfold capacity;lia|unfold wordModulus;lia].
Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run ld64 W U add sub set64 len64 bound.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl negb] in H.

Lemma finish_keeps k s sig t :
  locals s 4 = poolTop (heap s) ->
  U (poolIndex (poolTop (heap s))) + U (locals s 5) <= capacity (heap s) ->
  step P (exec P k) finish s = Ok (sig,t) -> Keeps (heap s) (heap t).
Proof.
  intros Base Fits Run. unfold finish in Run. reduce_body Run.
  destruct (invoke P (exec P k) "nat_trim" [locals s 4;locals s 5] s)
    as [[vs mid]|err] eqn:Trim; reduce_body Run; [|discriminate].
  destruct (AguaLPendingPoolTrim.trim _ _ _ _ _ _ Trim) as [Equal Short]. subst mid.
  destruct (bound (W 0) (words (heap s) (tier0 1))); reduce_body Run; [|discriminate].
  injection Run as Signal Final. subst t. cbn [heap setHeap setLoc]. rewrite Base.
  apply (commit (heap s) (hd (W 0) vs)). lia.
Qed.

Lemma multiply_keeps k a b s sig t :
  AguaLPendingPoolLoop.compatible 12 [4%nat;5%nat] (Seq a b) = true ->
  locals s 12 = W 1 -> locals s 4 = poolTop (heap s) ->
  U (poolIndex (poolTop (heap s))) + U (locals s 5) <= capacity (heap s) ->
  step P (exec P k) (multiply a b) s = Ok (sig,t) -> Keeps (heap s) (heap t).
Proof.
  intros Clean Tier Base Fits Run. unfold multiply in Run.
  rewrite <- runtime_sequence_associate in Run. cbn [step] in Run.
  destruct (bind_ok Run) as [[out mid] [Loops Tail]].
  destruct (AguaLPendingPoolLoop.loop k 12 [4%nat;5%nat] (Seq a b) s out mid Loops Clean Tier)
    as (Signal & Loc & Top & Cap & Low). subst out.
  apply (chain _ (heap mid)).
  - intros Small Hot. split.
    + change (capacity (heap mid) < 1099511627776). rewrite Cap. exact Small.
    + split; [unfold High;rewrite Top,Cap;exact Hot|exact Low].
  - apply (finish_keeps k mid sig t); [| |exact Tail].
    + rewrite (Loc 4%nat (or_intror (or_introl eq_refl))),Top. exact Base.
    + rewrite (Loc 5%nat (or_intror (or_intror (or_introl eq_refl)))),Top,Cap. exact Fits.
Qed.

Local Lemma plus x y : evalBin BAdd x y = add x y.
Proof. reflexivity. Qed.
Local Lemma minus x y : evalBin BSub x y = sub x y.
Proof. reflexivity. Qed.
Local Lemma shifted x : evalBin BShr x (W 40) = poolTier x.
Proof. reflexivity. Qed.
Local Opaque poolTier poolIndex multiply.

Theorem mul k a b c d m vs t : run P k "nat_mul" [a;b;c;d] m = Ok (vs,t) -> Keeps m t.
Proof.
  intros Run Small Hot.
  destruct (@invoke_body _ _ _ _ _ _ _ _ code (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
    as (r & last & Body & _ & Last). destruct k as [|k]; [rewrite exec_zero in Body;discriminate|].
  destruct layout as (first & second & Layout & Clean).
  rewrite Layout,exec_unroll in Body. unfold reserve in Body. reduce_body Body.
  destruct (ld64 m (tier0 1) (W 0)) as [base|err] eqn:Read; reduce_body Body; [|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Read) as At. change (poolTop m = base) in At. subst base.
  repeat rewrite plus in Body. repeat rewrite minus in Body. repeat rewrite shifted in Body.
  rewrite (AguaLPendingPoolLists.offset _ (proj1 Hot)) in Body.
  destruct (U (sub (len64 m (tierA 0 (poolTier (poolTop m)))) (poolIndex (poolTop m))) <? U (add b d))
    eqn:Guard; reduce_body Body; [discriminate|].
  apply Z.ltb_ge in Guard. pose proof (room _ _ Small Hot Guard) as Fits.
  injection Last as Eq. subst t.
  match type of Body with
  | step _ _ _ ?s = _ =>
    exact (multiply_keeps k first second s r last Clean (proj1 Hot) eq_refl Fits Body Small Hot)
  end.
Qed.
End AguaLPendingPoolMul.
Print Assumptions AguaLPendingPoolMul.mul.
