(** The real exponentiation loop alternates squarings and products.
    Prefix agreement composes at each newly advanced cursor, with no
    assumption on the exponent, operand lengths or trim results. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaPromotionList AguaLFrontIdGet AguaLEnvPromoteCv
  AguaLPendingScratchPool AguaLPendingPoolMul AguaLPendingPoolPow
  AguaLPendingWorkerUnary AguaLPendingWorkerPoolPrefix AguaLPendingWorkerLimbMul
  AguaLPendingTailMul AguaLPendingTailPow AguaCheckerSourceProgram AguaCheckerSourcePart034.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaPromotionList AguaLFrontIdGet AguaLPendingScratchPool AguaLPendingPoolPow.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerLimbPow.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque AguaCheckerSourceProgram exec invoke run ld64 W U add sub X64Words.eqb set64 len64 bound.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl negb] in H.

Lemma each k s sig t :
  step P (exec P k) iteration s = Ok (sig,t) -> Upper (heap s) -> High (heap s) ->
  PoolPrefixAgree (heap s) (heap t) (poolTop (heap s)).
Proof.
  intros Run Small Hot. unfold iteration,product in Run. reduce_body Run.
  destruct (ld64 (heap s) (tier0 1) (W 0)) as [a|err]; reduce_body Run; [|discriminate].
  rewrite invoke_from_run in Run. reduce_body Run.
  destruct (run P k "nat_mul" [locals s 3;locals s 4;locals s 3;locals s 4] (heap s))
    as [[vs mid]|err] eqn:Square; reduce_body Run; [|discriminate].
  pose proof (AguaLPendingWorkerLimbMul.mul _ _ _ _ _ _ _ _ Square Small Hot) as First.
  destruct (X64Words.eqb _ (W 0)) eqn:Bit; reduce_body Run.
  - injection Run as Signal Final. subst t. exact First.
  - destruct (ld64 mid (tier0 1) (W 0)) as [b|err]; reduce_body Run; [|discriminate].
    rewrite invoke_from_run in Run. reduce_body Run.
    destruct (run P k "nat_mul" [a;hd (W 0) vs;locals s 0;locals s 1] mid)
      as [[rs out]|err] eqn:Multiply; reduce_body Run; [|discriminate].
    injection Run as Signal Final. subst sig t.
    destruct (AguaLPendingPoolMul.mul _ _ _ _ _ _ _ _ Square Small Hot) as [Size [High1 _]].
    pose proof (AguaLPendingTailMul.mul _ _ _ _ _ _ _ _ Square Small Hot) as End.
    unfold AguaLPendingTailMul.Exact in End.
    pose proof (AguaLPendingWorkerLimbMul.mul _ _ _ _ _ _ _ _ Multiply Size High1) as Second.
    apply (pool_prefix_transitive _ _ _ _ First).
    intros i Before. apply Second. rewrite End. pose proof (U_range (hd (W 0) vs)). lia.
Qed.

Local Opaque iteration.
Lemma steps k s sig t :
  exec P k powers s = Ok (sig,t) -> Upper (heap s) -> High (heap s) ->
  PoolPrefixAgree (heap s) (heap t) (poolTop (heap s)).
Proof.
  revert s sig t. induction k as [|k IH]; intros s sig t Run Small Hot; [rewrite exec_zero in Run;discriminate|].
  rewrite exec_unroll in Run. cbn [step powers evalC evalCmp evalE bind] in Run.
  destruct (U (W 0) <? U (locals s 5)); cbn [bind] in Run.
  - destruct (step P (exec P k) iteration s) as [[out mid]|err] eqn:One;
      cbn [bind] in Run; [|discriminate].
    destruct (iteration_keeps _ _ _ _ One) as [Signal First]. subst out.
    destruct (First Small Hot) as [Size [High1 _]].
    pose proof (each _ _ _ _ One Small Hot) as Agree.
    pose proof (proj1 (AguaLPendingTailPow.each _ _ _ _ One Small Hot)) as Move.
    apply (pool_prefix_transitive _ _ _ _ Agree).
    intros i Before. apply (IH mid sig t Run Size High1).
    exact (Z.lt_le_trans _ _ _ Before Move).
  - injection Run as Signal Final. subst t. apply pool_prefix_reflexive.
Qed.

Local Opaque powers.
Lemma done k s sig t :
  step P (exec P k) finish s = Ok (sig,t) -> Upper (heap s) -> High (heap s) ->
  PoolPrefixAgree (heap s) (heap t) (poolTop (heap s)).
Proof.
  intro Run. cbn [finish step] in Run.
  destruct (bind_ok Run) as [[out mid] [Loop Tail]].
  rewrite <- exec_unroll in Loop.
  destruct (loop _ _ _ _ Loop) as [Signal Keep]. subst out.
  reduce_body Tail. injection Tail as Result Final. subst t. exact (steps _ _ _ _ Loop).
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

Theorem pow k a b c m vs t : run P k "nat_pow" [a;b;c] m = Ok (vs,t) -> Upper m -> High m ->
  PoolPrefixAgree m t (poolTop m).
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
  destruct (bound (W 0) (words mid (tier0 1))) eqn:Slot; reduce_body Body; [|discriminate].
  injection Last as Eq. subst t.
  destruct (single m _ (W 1) Hot Room eq_refl Small Hot) as [Size [High1 _]].
  destruct (AguaLPendingWorkerUnary.first m Small Hot Room Slot) as [New One].
  apply (pool_prefix_transitive m (AguaLPendingWorkerUnary.initial m) (heap last) _
    (AguaLPendingWorkerPoolPrefix.single m (W 1) (add (poolTop m) (W 1)) Hot)).
  intros i Before. apply (done _ _ _ _ Body Size High1).
  change (U i < U (poolTop (AguaLPendingWorkerUnary.initial m))). rewrite New,One. lia.
Qed.
End AguaLPendingWorkerLimbPow.
