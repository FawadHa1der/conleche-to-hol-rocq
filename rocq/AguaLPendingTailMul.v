(** On a successful multiplication the cursor advances by the exact
    length returned by nat_trim. The loops keep both the base and
    cursor intact. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaPool AguaLFrontIdGet AguaLRuntimeSequenceControl AguaLPendingScratchPool
  AguaLPendingPoolMul
  AguaCheckerSourceProgram AguaLEnvPromoteCv AguaLPendingPoolLists AguaLPendingPoolLoop
  AguaLPendingPoolAdd AguaLPendingWorkerLimb AguaCheckerSourcePart034.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaPool AguaLFrontIdGet AguaLRuntimeSequenceControl AguaLPendingScratchPool
  AguaLPendingPoolMul.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTailMul.
Local Notation P := AguaCheckerSourceProgram.

Module L := AguaLPendingWorkerLimb.
Definition Exact m vs t := U (poolTop t) = U (poolTop m) + U (hd (W 0) vs).

Local Opaque AguaCheckerSourceProgram exec invoke run ld64 W U add sub set64 len64 bound.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl negb] in H.

Lemma product k a b s sig t :
  AguaLPendingPoolLoop.compatible 12 [4%nat;5%nat] (Seq a b) = true ->
  locals s 12 = W 1 -> locals s 4 = poolTop (heap s) ->
  U (poolIndex (poolTop (heap s))) + U (locals s 5) <= capacity (heap s) ->
  step P (exec P k) (multiply a b) s = Ok (sig,t) -> Upper (heap s) -> Exact (heap s) (retVal sig) (heap t).
Proof.
  intros Clean Tier Base Fits Run Small. unfold multiply in Run.
  rewrite <- runtime_sequence_associate in Run. cbn [step] in Run.
  destruct (bind_ok Run) as [[out mid] [Loops Tail]].
  destruct (AguaLPendingPoolLoop.loop k 12 [4%nat;5%nat] (Seq a b) s out mid Loops Clean Tier)
    as (Signal & Loc & Top & Cap & Low). subst out.
  assert (Here : locals mid 4 = poolTop (heap mid)).
  { rewrite (Loc 4%nat (or_intror (or_introl eq_refl))),Top. exact Base. }
  assert (Room : U (poolIndex (poolTop (heap mid))) + U (locals mid 5) < 1099511627776).
  { rewrite (Loc 5%nat (or_intror (or_intror (or_introl eq_refl)))),Top.
    change (capacity (heap s) < 1099511627776) in Small. lia. }
  pose proof (proj2 (L.finish_exact AguaLPendingPoolAdd.Logic k mid sig t
    Here Room Tail)) as End.
  unfold Exact. rewrite Top in End. exact End.
Qed.

Local Opaque multiply.

Theorem mul k a b c d m vs t : run P k "nat_mul" [a;b;c;d] m = Ok (vs,t) -> Upper m -> High m -> Exact m vs t.
Proof.
  intros Run Small Hot.
  destruct (@invoke_body _ _ _ _ _ _ _ _ code (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
    as (r & last & Body & Values & Last). destruct k as [|k]; [rewrite exec_zero in Body;discriminate|].
  destruct layout as (first & second & Layout & Clean).
  rewrite Layout,exec_unroll in Body. unfold reserve in Body. reduce_body Body.
  destruct (ld64 m (tier0 1) (W 0)) as [base|err] eqn:Read; reduce_body Body; [|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Read) as At. change (poolTop m = base) in At. subst base.
  lazymatch type of Body with
  | context[?available <? ?needed] =>
    destruct (available <? needed) eqn:Guard; reduce_body Body; [discriminate|]
  end.
  change ((U (sub (len64 m (tierA 0 (poolTier (poolTop m))))
                  (sub (poolTop m) (evalBin BShl (poolTier (poolTop m)) (W 40))))
           <? U (add b d)) = false) in Guard.
  rewrite (AguaLPendingPoolLists.offset _ (proj1 Hot)) in Guard.
  apply Z.ltb_ge in Guard. pose proof (room _ _ Small Hot Guard) as Fits.
  injection Last as Eq. subst t vs.
  match type of Body with
  | step _ _ _ ?s = _ =>
    exact (product k first second s r last Clean (proj1 Hot) eq_refl Fits Body Small)
  end.
Qed.
End AguaLPendingTailMul.
