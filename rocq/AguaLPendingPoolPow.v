(** nat_pow writes the initial one to the high pool and then computes
    one square and at most one additional product per iteration. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaPool AguaLArenaPromotionList AguaLFrontIdGet AguaLEnvPromoteCv
  AguaLPendingScratchPool AguaLPendingPoolMul AguaCheckerSourceProgram AguaCheckerSourcePart034.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaPool AguaLArenaPromotionList AguaLFrontIdGet AguaLPendingScratchPool.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPoolPow.
Local Notation P := AguaCheckerSourceProgram.

Definition product x y :=
  Seq (Assign 6 (Ld64 1 (Const (W 0))))
    (Seq (Call [4%nat] "nat_mul" [Var 3;Var 4;Var x;Var y]) (Assign 3 (Var 6))).
Definition iteration :=
  Seq (Assign 5 (Binary BSub (Var 5) (Const (W 1))))
  (Seq (Assign 6 (Ld64 1 (Const (W 0))))
  (Seq (Call [4%nat] "nat_mul" [Var 3;Var 4;Var 3;Var 4])
  (Seq (Assign 3 (Var 6))
    (Ite (Compare Ne (Binary BAnd (Binary BShr (Var 2) (Var 5)) (Const (W 1))) (Const (W 0)))
      (product 0 1) Skip)))).
Definition powers := While (Compare Ult (Const (W 0)) (Var 5)) iteration.
Definition finish := Seq powers (Return [Var 3;Var 4]).
Definition initial :=
  Seq (Assign 3 (Ld64 1 (Const (W 0))))
  (Seq (Assign 6 (Binary BShr (Var 3) (Const (W 40))))
  (Seq (Assign 7 (Binary BAnd (Var 3) (Const (W 1099511627775))))
  (Seq (Ite (Compare Ule (Len64T 0 (Var 6)) (Var 7)) (Stop (Const (W 0))) Skip)
  (Seq (St64T 0 (Var 6) (Var 7) (Const (W 1)))
  (Seq (St64 1 (Const (W 0)) (Binary BAdd (Var 3) (Const (W 1))))
  (Seq (Assign 4 (Const (W 1))) (Seq (Assign 5 (Const (W 25))) finish))))))).

Lemma code : lookup P "nat_pow" = Some AguaCheckerSourceFn1110.
Proof. reflexivity. Qed.
Lemma layout : body AguaCheckerSourceFn1110 = initial.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run ld64 W U add sub X64Words.eqb set64 len64 bound.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl negb] in H.

Lemma iteration_keeps k s sig t :
  step P (exec P k) iteration s = Ok (sig,t) -> sig = Normal /\ Keeps (heap s) (heap t).
Proof.
  intro Run. unfold iteration,product in Run. reduce_body Run.
  destruct (ld64 (heap s) (tier0 1) (W 0)) as [a|err]; reduce_body Run; [|discriminate].
  rewrite invoke_from_run in Run. reduce_body Run.
  destruct (run P k "nat_mul" [locals s 3;locals s 4;locals s 3;locals s 4] (heap s))
    as [[vs mid]|err] eqn:Square; reduce_body Run; [|discriminate].
  pose proof (AguaLPendingPoolMul.mul _ _ _ _ _ _ _ _ Square) as First.
  destruct (X64Words.eqb _ (W 0)) eqn:Bit; reduce_body Run.
  - injection Run as Signal Final. subst sig t. exact (conj eq_refl First).
  - destruct (ld64 mid (tier0 1) (W 0)) as [b|err]; reduce_body Run; [|discriminate].
    rewrite invoke_from_run in Run. reduce_body Run.
    destruct (run P k "nat_mul" [a;hd (W 0) vs;locals s 0;locals s 1] mid)
      as [[rs out]|err] eqn:Multiply; reduce_body Run; [|discriminate].
    injection Run as Signal Final. subst sig t.
    exact (conj eq_refl (chain _ _ _ First (AguaLPendingPoolMul.mul _ _ _ _ _ _ _ _ Multiply))).
Qed.

Local Opaque iteration.
Lemma loop k s sig t :
  exec P k powers s = Ok (sig,t) -> sig = Normal /\ Keeps (heap s) (heap t).
Proof.
  revert s sig t. induction k as [|k IH]; intros s sig t Run; [rewrite exec_zero in Run;discriminate|].
  rewrite exec_unroll in Run. cbn [step powers evalC evalCmp evalE bind] in Run.
  destruct (U (W 0) <? U (locals s 5)); cbn [bind] in Run.
  - destruct (step P (exec P k) iteration s) as [[out mid]|err] eqn:One;
      cbn [bind] in Run; [|discriminate].
    destruct (iteration_keeps _ _ _ _ One) as [Signal First]. subst out.
    destruct (IH mid sig t Run) as [Done More]. exact (conj Done (chain _ _ _ First More)).
  - injection Run as Signal Final. subst sig t. exact (conj eq_refl (refl _)).
Qed.

Local Opaque powers.
Lemma finish_keeps k s sig t :
  step P (exec P k) finish s = Ok (sig,t) -> Keeps (heap s) (heap t).
Proof.
  intro Run. cbn [finish step] in Run.
  destruct (bind_ok Run) as [[out mid] [Loop Tail]].
  rewrite <- exec_unroll in Loop.
  destruct (loop _ _ _ _ Loop) as [Signal Keep]. subst out.
  reduce_body Tail. injection Tail as Result Final. subst t. exact Keep.
Qed.

Local Lemma plus x y : evalBin BAdd x y = add x y.
Proof. reflexivity. Qed.
Local Lemma shifted x : evalBin BShr x (W 40) = poolTier x.
Proof. reflexivity. Qed.
Local Lemma masked x : evalBin BAnd x (W 1099511627775) = poolIndex x.
Proof. reflexivity. Qed.
Local Opaque poolTier poolIndex finish.
Local Ltac expand H :=
  repeat rewrite plus in H; repeat rewrite shifted in H; repeat rewrite masked in H.

Theorem pow k a b c m vs t : run P k "nat_pow" [a;b;c] m = Ok (vs,t) -> Keeps m t.
Proof.
  intros Run Small Hot.
  destruct (@invoke_body _ _ _ _ _ _ _ _ code (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
    as (r & last & Body & _ & Last). destruct k as [|k]; [rewrite exec_zero in Body;discriminate|].
  rewrite layout,exec_unroll in Body. unfold initial in Body. reduce_body Body.
  destruct (ld64 m (tier0 1) (W 0)) as [base|err] eqn:Read; reduce_body Body; [|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Read) as At. change (poolTop m = base) in At. subst base.
  expand Body.
  destruct (U (len64 m (tierA 0 (poolTier (poolTop m)))) <=? U (poolIndex (poolTop m)));
    reduce_body Body; [discriminate|]. expand Body.
  destruct (bound (poolIndex (poolTop m)) (words m (tierA 0 (poolTier (poolTop m))))) eqn:Room;
    reduce_body Body; [|discriminate]. expand Body.
  set (mid := set64 m (tierA 0 (poolTier (poolTop m))) (poolIndex (poolTop m)) (W 1)) in *.
  destruct (bound (W 0) (words mid (tier0 1))); reduce_body Body; [|discriminate].
  injection Last as Eq. subst t.
  exact (chain _ _ _ (single m _ (W 1) Hot Room eq_refl) (finish_keeps _ _ _ _ Body) Small Hot).
Qed.
End AguaLPendingPoolPow.
Print Assumptions AguaLPendingPoolPow.pow.
