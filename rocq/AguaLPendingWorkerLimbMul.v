(** The concrete multiplication loops preserve every read below the
    starting top. Neither input needs an extra precondition, even if
    the addition of the two input sizes might wrap. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaSlots AguaLArenaPool AguaLArenaPoolPrefix AguaLFrontIdGet AguaLEnvPromoteCv
  AguaLPendingScratchPool AguaLPendingPoolLoop AguaLPendingPoolLists
  AguaLPendingPoolMul AguaLPendingPoolTrim AguaLPendingWorkerPoolPrefix
  AguaLPendingWorkerLimbFill AguaLPendingWorkerLimbMac AguaLPendingWorkerLimbLoop
  AguaCheckerSourceProgram AguaCheckerSourcePart034.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaSlots AguaLArenaPool AguaLArenaPoolPrefix AguaLFrontIdGet
  AguaLPendingScratchPool AguaLPendingPoolMul
  AguaLPendingWorkerLimbFill AguaLPendingWorkerLimbMac.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerLimbMul.
Local Notation P := AguaCheckerSourceProgram.

Definition zeroes := cycle 6 1 (clearCell 12 6).
Definition work input a b v tail := cycle 7 3 (outer input a b v tail).
Lemma shape : exists input a b v tail,
  body AguaCheckerSourceFn1089 = reserve (multiply zeroes (work input a b v tail)) /\
  Mac a b v tail.
Proof.
  cbn [body AguaCheckerSourceFn1089]. unfold reserve,multiply,zeroes,work,outer,inner,cycle,carry,
    write,inc,clearCell,finish.
  do 5 eexists. split; [reflexivity|]. repeat split;reflexivity.
Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run ld64 W U add sub set64 len64 bound.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl negb] in H.

Lemma trim k s sig t base :
  step P (exec P k) finish s = Ok (sig,t) -> PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intro Run. unfold finish in Run. reduce_body Run.
  destruct (invoke P (exec P k) "nat_trim" [locals s 4;locals s 5] s)
    as [[vs mid]|err] eqn:Trim; reduce_body Run; [|discriminate].
  destruct (AguaLPendingPoolTrim.trim _ _ _ _ _ _ Trim) as [Equal Short]. subst mid.
  destruct (bound (W 0) (words (heap s) (tier0 1))); reduce_body Run; [|discriminate].
  injection Run as Signal Final. subst t. exact (AguaLPendingWorkerPoolPrefix.publish _ _ _).
Qed.

Lemma product k input a b v tail s sig t base :
  Mac a b v tail -> poolTier base = W 1 -> Pointer base 12 s ->
  locals s 6 = W 0 -> locals s 7 = W 0 ->
  step P (exec P k) (multiply zeroes (work input a b v tail)) s = Ok (sig,t) ->
  PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intros Form Hot Ptr I J Run.
  destruct (AguaLPendingWorkerLimbLoop.sequential k zeroes (Seq (work input a b v tail) finish)
    s sig t Run) as (out & u & First & Next).
  destruct (fill base 12 6 1 k s out u Hot eq_refl Ptr I First)
    as (Done & Ready & Space & Agree).
  destruct (AguaLPendingPoolLoop.loop k 12 [7%nat] zeroes s out u First eq_refl (proj1 Ptr))
    as [_ [Loc _]].
  assert (Start : Column base 12 1 7 u).
  { split; [exact Ready|]. rewrite (Loc 7%nat (or_intror (or_introl eq_refl))),J,zero_unsigned.
    lia. }
  destruct (AguaLPendingWorkerLimbLoop.sequential _ _ _ _ _ _ (Next Done))
    as (st & w & More & Last).
  destruct (columns _ _ _ _ _ _ _ _ _ _ Hot Form Start More) as [Normal2 Cells].
  exact (pool_prefix_transitive _ _ _ _ Agree
    (pool_prefix_transitive _ _ _ _ Cells (trim _ _ _ _ base (Last Normal2)))).
Qed.

Local Opaque multiply.
Theorem mul k a b c d m vs t :
  run P k "nat_mul" [a;b;c;d] m = Ok (vs,t) -> Upper m -> High m ->
  PoolPrefixAgree m t (poolTop m).
Proof.
  intros Run Small Hot.
  destruct (@invoke_body _ _ _ _ _ _ _ _ code (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
    as (r & last & Body & _ & Last). destruct k as [|k]; [rewrite exec_zero in Body;discriminate|].
  destruct shape as (input & x & y & v & tail & Layout & Form).
  rewrite Layout,exec_unroll in Body. unfold reserve in Body. reduce_body Body.
  destruct (ld64 m (tier0 1) (W 0)) as [base|err] eqn:Read; reduce_body Body; [|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Read) as At. change (poolTop m = base) in At. subst base.
  lazymatch type of Body with
  | context[?available <? ?needed] =>
    destruct (available <? needed) eqn:Guard; reduce_body Body; [discriminate|]
  end.
  injection Last as Eq. subst t.
  match type of Body with
  | step _ _ _ ?s = _ =>
    exact (product k input x y v tail s r last (poolTop m) Form (proj1 Hot)
      (conj (proj1 Hot) (conj (AguaLPendingPoolLists.offset _ (proj1 Hot)) Small))
      eq_refl eq_refl Body)
  end.
Qed.
End AguaLPendingWorkerLimbMul.
