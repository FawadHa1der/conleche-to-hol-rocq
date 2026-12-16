(** The quotient always lies below the new cursor. A nonzero divisor
    also gives a fresh remainder slice. Only the zero-divisor remainder
    may refer back to the dividend. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLRuntimeSequenceControl
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPromotionList AguaLFrontIdGet
  AguaLPendingScratchPool AguaLPendingPoolTrim AguaLPendingPoolDivStep
  AguaLPendingPoolDivLoops AguaLPendingPoolDiv
  AguaCheckerSourceProgram AguaLPendingLiteralSweep AguaLPendingHighFrame AguaLPendingHighRows
  AguaLArenaSlots AguaLEnvPromoteCv AguaCheckerSourcePart033.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLRuntimeSequenceControl
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPromotionList AguaLFrontIdGet
  AguaLPendingScratchPool AguaLPendingPoolTrim AguaLPendingPoolDivStep
  AguaLPendingPoolDivLoops AguaLPendingPoolDiv AguaLPendingHighRows AguaLArenaSlots.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingLiteralDiv.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque AguaCheckerSourceProgram exec invoke run ld64 W U add sub set64 bound.

Definition Both m vs :=
  Inside m (hd (W 0) vs) (hd (W 0) (tl vs)) /\
  Inside m (hd (W 0) (tl (tl vs))) (hd (W 0) (tl (tl (tl vs)))).

Lemma enough m n p : Upper m -> High m ->
  U n <= U (free m) -> U p <= U (sub (free m) n) ->
  U (poolIndex (poolTop m)) + U n + U p < 1099511627776.
Proof.
  intros Small Hot First Second.
  change (capacity m < 1099511627776) in Small.
  pose proof (proj2 Hot) as Starts.
  pose proof (pool_index_bound (poolTop m)). pose proof (U_range n). pose proof (U_range p).
  assert (Len : U (len64 m (tierA 0 (poolTier (poolTop m)))) = capacity m).
  { rewrite (proj1 Hot). unfold len64. rewrite U_W. apply Z.mod_small.
    change (0 <= capacity m < wordModulus). unfold wordModulus. lia. }
  assert (Free : U (free m) = capacity m - U (poolIndex (poolTop m))).
  { unfold free. rewrite sub_unsigned, Len. apply Z.mod_small. unfold wordModulus. lia. }
  rewrite Free in First. rewrite sub_unsigned, Free in Second.
  rewrite Z.mod_small in Second by (unfold wordModulus; lia).
  lia.
Qed.

Lemma two m n p :
  U (poolIndex (poolTop m)) + U n + U p < 1099511627776 ->
  U (add (poolTop m) n) = U (poolTop m) + U n /\
  U (add (add (poolTop m) n) p) = U (poolTop m) + U n + U p.
Proof.
  intro Fit. pose proof (U_range p). pose proof (U_range n).
  pose proof (pool_index_bound (poolTop m)).
  pose proof (pool_slice_add_unsigned (poolTop m) n ltac:(lia)) as First.
  split;[exact First|]. rewrite add_assoc,pool_slice_add_unsigned.
  - rewrite add_unsigned,Z.mod_small by (unfold wordModulus;lia). lia.
  - rewrite add_unsigned,Z.mod_small by (unfold wordModulus;lia). lia.
Qed.

Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl] in H.

Lemma published k s sig t n :
  locals s 4 = poolTop (heap s) -> locals s 1 = n ->
  locals s 6 = add (poolTop (heap s)) n ->
  U (poolIndex (poolTop (heap s))) + U n + U (locals s 5) < 1099511627776 ->
  step P (exec P k) finish s = Ok (sig,t) -> Both (heap t) (retVal sig).
Proof.
  intros Base Width Ptr Fit Run. unfold finish in Run. reduce_body Run.
  destruct (invoke P (exec P k) "nat_trim" [locals s 4;locals s 1] s)
    as [[vs mid]|err] eqn:First; reduce_body Run; [|discriminate].
  destruct (trim _ _ _ _ _ _ First) as [Equal Quot]. subst mid. reduce_body Run.
  match type of Run with
  | context [invoke _ _ "nat_trim" ?args ?midState] =>
    destruct (invoke P (exec P k) "nat_trim" args midState) as [[ws doneState]|err] eqn:Second;
      reduce_body Run; [|discriminate]
  end.
  destruct (trim _ _ _ _ _ _ Second) as [Same Rem]. subst doneState. reduce_body Run.
  change (U (hd (W 0) ws) <= U (locals s 5)) in Rem.
  destruct (bound (W 0) (words (heap s) (tier0 1))) eqn:Slot; reduce_body Run; [|discriminate].
  injection Run as Returned End. subst sig t.
  change (Both (set64 (heap s) (tier0 1) (W 0) (add (locals s 6) (locals s 5)))
    [locals s 4;hd (W 0) vs;locals s 6;hd (W 0) ws]).
  rewrite Base, Ptr. rewrite Width in Quot.
  destruct (two _ _ _ Fit) as [Partial Total].
  unfold Both,Inside. cbn [hd tl]. rewrite (AguaLPendingHighFrame.cursor _ _ Slot),Total,Partial.
  pose proof (U_range (locals s 5)). split;intros;lia.
Qed.

Local Opaque finish.
Lemma divisor k s sig t n :
  locals s 14 = W 1 -> poolTier (locals s 6) = W 1 ->
  locals s 4 = poolTop (heap s) -> locals s 1 = n ->
  locals s 6 = add (poolTop (heap s)) n ->
  U (poolIndex (poolTop (heap s))) + U n + U (locals s 5) < 1099511627776 ->
  step P (exec P k) divide s = Ok (sig,t) -> Both (heap t) (retVal sig).
Proof.
  intros Tier Base Top0 Width Ptr Fit Run.
  unfold divide in Run. do 3 rewrite <- runtime_sequence_associate in Run.
  change (step P (exec P k) (Seq loops finish) s = Ok (sig,t)) in Run.
  cbn [step] in Run.
  destruct (bind_ok Run) as [[out mid] [Sweep Tail]].
  destruct (AguaLPendingLiteralSweep.loops_good k s out mid Sweep Tier Base)
    as (NormalStep & Loc & Top & Cap & Low). subst out.
  refine (published k mid sig t n _ _ _ _ Tail).
  - rewrite (Loc 4%nat ltac:(unfold AguaLPendingLiteralSweep.held;cbn;auto)),Top. exact Top0.
  - rewrite (Loc 1%nat ltac:(unfold AguaLPendingLiteralSweep.held;cbn;auto 7)). exact Width.
  - rewrite (Loc 6%nat ltac:(unfold AguaLPendingLiteralSweep.held;cbn;auto 6)),Top. exact Ptr.
  - rewrite (Loc 5%nat ltac:(unfold AguaLPendingLiteralSweep.held;cbn;auto)),Top. exact Fit.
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
  run P k "nat_divmod" [a;b;c;d] m = Ok (vs,t) -> Upper m -> High m ->
  Inside t (hd (W 0) vs) (hd (W 0) (tl vs)) /\
  ((d = W 0 -> Inside m a b) ->
   Inside t (hd (W 0) (tl (tl vs))) (hd (W 0) (tl (tl (tl vs))))).
Proof.
  intros Call Small Hot.
  destruct (@invoke_body _ _ _ _ _ _ _ _ code (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Call))
    as (sig & u & Body & Values & Last).
  destruct k as [|j]; [rewrite exec_zero in Body; discriminate|].
  injection Last as Eq. subst t vs. rewrite exec_unroll in Body.
  rewrite layout in Body. unfold reserve in Body. reduce_body Body.
  destruct (ld64 m (tier0 1) (W 0)) as [base|err] eqn:Read;
    reduce_body Body; [|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Read) as At. change (poolTop m = base) in At. subst base.
  destruct (X64Words.eqb d (W 0)) eqn:Zero; reduce_body Body.
  - match type of Body with
    | context [invoke _ _ "nat_trim" ?args ?s] =>
      destruct (invoke P (exec P j) "nat_trim" args s) as [[ws mid]|err] eqn:Trim;
        reduce_body Body; [|discriminate]
    end.
    destruct (trim _ _ _ _ _ _ Trim) as [Same Short]. subst mid. reduce_body Body.
    injection Body as Signal End. subst sig u.
    change (U (hd (W 0) ws) <= U b) in Short.
    change (Inside m (poolTop m) (W 0) /\ ((d = W 0 -> Inside m a b) -> Inside m a (hd (W 0) ws))).
    split;[intro Positive;rewrite zero_unsigned in Positive;lia|].
    intros Old Positive. apply X64Words.eqb_spec in Zero.
    specialize (Old Zero ltac:(lia)). lia.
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
    pose proof (enough m b (add d (W 1)) Small Hot First Second) as Space.
    match type of Body with
    | step _ _ _ ?s = _ =>
      destruct (divisor j s sig u b (proj1 Hot) Tier eq_refl eq_refl eq_refl Space Body)
        as [Quot Rem]
    end.
    exact (conj Quot (fun _ => Rem)).
Qed.

End AguaLPendingLiteralDiv.
