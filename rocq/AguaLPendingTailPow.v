(** The saved base in local 3 and the returned width in local 4 identify
    a slice ending at the cursor. Each square or optional product replaces
    both with a new slice. The first single word provides the loop base. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLArenaSlots
  AguaLArenaPool AguaLArenaPromotionList AguaLFrontIdGet AguaLPendingScratchPool
  AguaLPendingPoolPow
  AguaCheckerSourceProgram AguaLEnvPromoteCv AguaLPendingPoolMul AguaLPendingTailMul
  AguaLPendingWorkerUnary AguaCheckerSourcePart034.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLArenaSlots
  AguaLArenaPool AguaLArenaPromotionList AguaLFrontIdGet AguaLPendingScratchPool
  AguaLPendingPoolPow.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTailPow.
Local Notation P := AguaCheckerSourceProgram.

Module M := AguaLPendingTailMul.
Module A := AguaLPendingWorkerUnary.
Definition Point s := U (poolTop (heap s)) = U (locals s 3) + U (locals s 4).
Definition Slice vs m :=
  U (poolTop m) = U (hd (W 0) vs) + U (hd (W 0) (tl vs)).
Definition Advance m t := U (poolTop m) <= U (poolTop t).

Lemma grows m vs t : M.Exact m vs t -> Advance m t.
Proof.
  unfold M.Exact,Advance. intro End. rewrite End.
  pose proof (U_range (hd (W 0) vs)). lia.
Qed.
Local Opaque AguaCheckerSourceProgram exec invoke run ld64 W U add sub X64Words.eqb set64 len64 bound.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl negb] in H.


Lemma each k s sig t :
  step P (exec P k) iteration s = Ok (sig,t) -> Upper (heap s) -> High (heap s) ->
  Advance (heap s) (heap t) /\ Point t.
Proof.
  intros Run Small Hot. unfold iteration,product in Run. reduce_body Run.
  destruct (ld64 (heap s) (tier0 1) (W 0)) as [a|err] eqn:Read; reduce_body Run; [|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Read) as At. change (poolTop (heap s) = a) in At.
  rewrite invoke_from_run in Run. reduce_body Run.
  destruct (run P k "nat_mul" [locals s 3;locals s 4;locals s 3;locals s 4] (heap s))
    as [[vs mid]|err] eqn:Square; reduce_body Run; [|discriminate].
  pose proof (M.mul _ _ _ _ _ _ _ _ Square Small Hot) as End.
  pose proof (grows _ _ _ End) as First.
  destruct (X64Words.eqb _ (W 0)) eqn:Bit; reduce_body Run.
  - injection Run as Signal Final. subst t a. exact (conj First End).
  - destruct (ld64 mid (tier0 1) (W 0)) as [b|err] eqn:Read2; reduce_body Run; [|discriminate].
    pose proof (front_id_ld64 _ _ _ _ Read2) as At2. change (poolTop mid = b) in At2.
    rewrite invoke_from_run in Run. reduce_body Run.
    destruct (run P k "nat_mul" [a;hd (W 0) vs;locals s 0;locals s 1] mid)
      as [[rs out]|err] eqn:Multiply; reduce_body Run; [|discriminate].
    injection Run as Signal Final. subst t b.
    destruct (AguaLPendingPoolMul.mul _ _ _ _ _ _ _ _ Square Small Hot) as [Size [High1 _]].
    pose proof (M.mul _ _ _ _ _ _ _ _ Multiply Size High1) as Last.
    exact (conj (Z.le_trans _ _ _ First (grows _ _ _ Last)) Last).
Qed.

Local Opaque iteration.
Lemma iterations k s sig t :
  exec P k powers s = Ok (sig,t) -> Upper (heap s) -> High (heap s) -> Point s ->
  Advance (heap s) (heap t) /\ Point t.
Proof.
  revert s sig t. induction k as [|k IH]; intros s sig t Run Small Hot Base;
    [rewrite exec_zero in Run;discriminate|].
  rewrite exec_unroll in Run. cbn [step powers evalC evalCmp evalE bind] in Run.
  destruct (U (W 0) <? U (locals s 5)); cbn [bind] in Run.
  - destruct (step P (exec P k) iteration s) as [[out mid]|err] eqn:One;
      cbn [bind] in Run; [|discriminate].
    destruct (each _ _ _ _ One Small Hot) as [First Here].
    destruct (iteration_keeps _ _ _ _ One) as [Signal Keep]. subst out.
    destruct (Keep Small Hot) as [Size [High1 _]].
    destruct (IH mid sig t Run Size High1 Here) as [More Last].
    exact (conj (Z.le_trans _ _ _ First More) Last).
  - injection Run as Signal Final. subst t. exact (conj (Z.le_refl _) Base).
Qed.

Local Opaque powers.
Lemma result k s sig t :
  step P (exec P k) finish s = Ok (sig,t) -> Upper (heap s) -> High (heap s) -> Point s ->
  Advance (heap s) (heap t) /\ Slice (retVal sig) (heap t).
Proof.
  intros Run Small Hot Base. cbn [finish step] in Run.
  destruct (bind_ok Run) as [[out mid] [Loop Tail]].
  rewrite <- exec_unroll in Loop.
  destruct (iterations _ _ _ _ Loop Small Hot Base) as [More Last].
  destruct (loop _ _ _ _ Loop) as [Signal Keep]. subst out.
  reduce_body Tail. injection Tail as Code Final. subst sig t. exact (conj More Last).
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

Theorem pow k a b c m vs t :
  run P k "nat_pow" [a;b;c] m = Ok (vs,t) -> Upper m -> High m ->
  Advance m t /\ Slice vs t.
Proof.
  intros Run Small Hot.
  destruct (@invoke_body _ _ _ _ _ _ _ _ code (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
    as (r & last & Body & Values & Last). destruct k as [|k]; [rewrite exec_zero in Body;discriminate|].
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
  injection Last as Eq. subst t vs.
  destruct (A.first m Small Hot Room Slot) as [Cursor One].
  destruct (single m _ (W 1) Hot Room eq_refl Small Hot) as [Size [High1 _]].
  assert (Init : U (poolTop (A.initial m)) = U (poolTop m) + U (W 1)).
  { rewrite Cursor,One,one_unsigned. reflexivity. }
  destruct (result _ _ _ _ Body Size High1 Init) as [More Final].
  assert (Start : Advance m (A.initial m)).
  { unfold Advance. rewrite Init,one_unsigned. lia. }
  exact (conj (Z.le_trans _ _ _ Start More) Final).
Qed.
End AguaLPendingTailPow.
