(** A zero divisor returns without changing the heap. Otherwise,
    the two reserved lengths, including the extra carry word, give
    the new cursor. It does not depend on either trimmed length. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLRuntimeSequenceControl
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPromotionList AguaLFrontIdGet
  AguaLPendingScratchPool AguaLPendingPoolTrim AguaLPendingPoolDivStep
  AguaLPendingPoolDivLoops AguaLPendingPoolDiv
  AguaCheckerSourceProgram AguaLPendingWorkerLimb AguaCheckerSourcePart033.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLRuntimeSequenceControl
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPromotionList AguaLFrontIdGet
  AguaLPendingScratchPool AguaLPendingPoolTrim AguaLPendingPoolDivStep
  AguaLPendingPoolDivLoops AguaLPendingPoolDiv.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTailDiv.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque AguaCheckerSourceProgram exec invoke run ld64 W U add sub set64 bound.

Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl] in H.

Lemma published k s sig t n :
  locals s 6 = add (poolTop (heap s)) n ->
  U (poolIndex (poolTop (heap s))) + U (add n (locals s 5)) <= capacity (heap s) ->
  step P (exec P k) finish s = Ok (sig,t) -> Upper (heap s) -> U (poolTop (heap s)) <= U (poolTop (heap t)).
Proof.
  intros Ptr Fit Run Small. unfold finish in Run. reduce_body Run.
  destruct (invoke P (exec P k) "nat_trim" [locals s 4;locals s 1] s)
    as [[vs mid]|err] eqn:First; reduce_body Run; [|discriminate].
  pose proof (proj1 (trim _ _ _ _ _ _ First)) as Equal. subst mid. reduce_body Run.
  match type of Run with
  | context [invoke _ _ "nat_trim" ?args ?midState] =>
    destruct (invoke P (exec P k) "nat_trim" args midState) as [[ws doneState]|err] eqn:Second;
      reduce_body Run; [|discriminate]
  end.
  pose proof (proj1 (trim _ _ _ _ _ _ Second)) as Same. subst doneState. reduce_body Run.
  destruct (bound (W 0) (words (heap s) (tier0 1))) eqn:Slot; reduce_body Run; [|discriminate].
  injection Run as _ End. subst t. cbn [heap setHeap setLoc].
  change (U (poolTop (heap s)) <= U (poolTop
    (set64 (heap s) (tier0 1) (W 0) (add (locals s 6) (locals s 5))))).
  rewrite Ptr, add_assoc.
  change (capacity (heap s) < 1099511627776) in Small.
  pose proof (proj2 (AguaLPendingWorkerLimb.release (heap s) (add n (locals s 5))
    ltac:(lia) Slot)) as Top.
  rewrite Top. cbn [hd]. pose proof (U_range (add n (locals s 5))). lia.
Qed.

Local Opaque finish.
Lemma divisor k s sig t n :
  locals s 14 = W 1 -> poolTier (locals s 6) = W 1 ->
  locals s 6 = add (poolTop (heap s)) n ->
  U (poolIndex (poolTop (heap s))) + U (add n (locals s 5)) <= capacity (heap s) ->
  step P (exec P k) divide s = Ok (sig,t) ->
  Upper (heap s) -> U (poolTop (heap s)) <= U (poolTop (heap t)).
Proof.
  intros Tier Base Ptr Fit Run Small.
  unfold divide in Run. do 3 rewrite <- runtime_sequence_associate in Run.
  change (step P (exec P k) (Seq loops finish) s = Ok (sig,t)) in Run.
  cbn [step] in Run.
  destruct (bind_ok Run) as [[out mid] [Sweep Tail]].
  destruct (loops_good k s out mid Sweep Tier Base)
    as (NormalStep & Loc & Top & Cap & Low). subst out.
  rewrite <- Top. refine (published k mid sig t n _ _ Tail _).
  - rewrite (Loc 6%nat (or_intror (or_intror (or_intror (or_introl eq_refl))))),Top.
    exact Ptr.
  - rewrite (Loc 5%nat (or_intror (or_intror (or_introl eq_refl)))),Top,Cap. exact Fit.
  - change (capacity (heap mid) < 1099511627776). rewrite Cap. exact Small.
Qed.

Local Lemma plus x y : evalBin BAdd x y = add x y.
Proof. reflexivity. Qed.
Local Lemma minus x y : evalBin BSub x y = sub x y.
Proof. reflexivity. Qed.
Local Lemma shifted x : evalBin BShr x (W 40) = poolTier x.
Proof. reflexivity. Qed.
Local Lemma masked x : evalBin BAnd x (W 1099511627775) = poolIndex x.
Proof. reflexivity. Qed.
Local Opaque poolTier poolIndex divide len64.
Local Ltac expand H :=
  repeat rewrite plus in H; repeat rewrite minus in H;
  repeat rewrite shifted in H; repeat rewrite masked in H.

Theorem divmod k a b c d m vs t :
  run P k "nat_divmod" [a;b;c;d] m = Ok (vs,t) -> Upper m -> High m -> U (poolTop m) <= U (poolTop t).
Proof.
  intros Call Small Hot.
  destruct (opened _ _ _ _ _ _ _ code Call) as (j & sig & u & Body & Last). subst t.
  rewrite layout in Body. unfold reserve in Body. reduce_body Body.
  destruct (ld64 m (tier0 1) (W 0)) as [base|err] eqn:Read;
    reduce_body Body; [|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Read) as At. change (poolTop m = base) in At. subst base.
  destruct (X64Words.eqb d (W 0)); reduce_body Body.
  - match type of Body with
    | context [invoke _ _ "nat_trim" ?args ?s] =>
      destruct (invoke P (exec P j) "nat_trim" args s) as [[ws mid]|err] eqn:Trim;
        reduce_body Body; [|discriminate]
    end.
    pose proof (proj1 (trim _ _ _ _ _ _ Trim)) as Same. subst mid. reduce_body Body.
    injection Body as _ End. subst u. apply Z.le_refl.
  - expand Body.
    destruct (U (sub (len64 m (tierA 0 (poolTier (poolTop m)))) (poolIndex (poolTop m))) <? U b)
      eqn:First; reduce_body Body; [discriminate|]. expand Body.
    lazymatch type of Body with
    | context [(?lhs <? ?rhs)%Z] =>
      destruct (lhs <? rhs)%Z eqn:Second; reduce_body Body; [discriminate Body|]
    end.
    expand Body.
    apply Z.ltb_ge in First. apply Z.ltb_ge in Second.
    destruct (room m b (add d (W 1)) Small Hot First Second) as [Tier Fit].
    match type of Body with
    | step _ _ _ ?s = _ =>
      exact (divisor j s sig u b (proj1 Hot) Tier eq_refl Fit Body Small)
    end.
Qed.

End AguaLPendingTailDiv.
