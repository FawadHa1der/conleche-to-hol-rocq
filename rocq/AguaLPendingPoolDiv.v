(** The generated nat_divmod reserves two consecutive slices before
    performing any division. The two guards are decoded in order.
    No bound on the abstract size of either operand is assumed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLRuntimeSequenceControl
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPromotionList AguaLFrontIdGet
  AguaLPendingScratchPool AguaLPendingPoolTrim AguaLPendingPoolDivStep
  AguaLPendingPoolDivLoops
  AguaCheckerSourceProgram AguaCheckerSourcePart033.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLRuntimeSequenceControl
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPromotionList AguaLFrontIdGet
  AguaLPendingScratchPool AguaLPendingPoolTrim AguaLPendingPoolDivStep
  AguaLPendingPoolDivLoops.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPoolDiv.
Local Notation P := AguaCheckerSourceProgram.

Definition finish :=
  Seq (Call [8%nat] "nat_trim" [Var 4;Var 1])
    (Seq (Call [11%nat] "nat_trim" [Var 6;Var 5])
      (Seq (St64 1 (Const (W 0)) (Binary BAdd (Var 6) (Var 5)))
        (Return [Var 4;Var 8;Var 6;Var 11]))).

Definition divide :=
  Seq zeroing (Seq (Assign 12 (Binary BAdd (Var 0) (Var 1)))
    (Seq (Assign 13 (Var 6)) (Seq outer finish))).

Definition reserve tail :=
  Seq (Assign 4 (Ld64 1 (Const (W 0))))
  (Seq (Assign 14 (Binary BShr (Var 4) (Const (W 40))))
  (Seq (Assign 15 (Binary BAnd (Var 4) (Const (W 1099511627775))))
  (Seq (Ite (Compare Eq (Var 3) (Const (W 0)))
    (Seq (Call [11%nat] "nat_trim" [Var 0;Var 1])
      (Return [Var 4;(Const (W 0));Var 0;Var 11])) Skip)
  (Seq (Assign 5 (Binary BAdd (Var 3) (Const (W 1))))
  (Seq (Ite (Compare Ult (Binary BSub (Len64T 0 (Var 14)) (Var 15)) (Var 1))
    (Stop (Const (W 0))) Skip)
  (Seq (Ite (Compare Ult
    (Binary BSub (Binary BSub (Len64T 0 (Var 14)) (Var 15)) (Var 1)) (Var 5))
    (Stop (Const (W 0))) Skip)
  (Seq (Assign 6 (Binary BAdd (Var 4) (Var 1))) tail))))))).

Lemma code : lookup P "nat_divmod" = Some AguaCheckerSourceFn1065.
Proof. reflexivity. Qed.
Lemma layout : body AguaCheckerSourceFn1065 = reserve divide.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run ld64 W U add sub set64 bound.
Definition free m :=
  sub (len64 m (tierA 0 (poolTier (poolTop m)))) (poolIndex (poolTop m)).

Lemma room m n p : Upper m -> High m ->
  U n <= U (free m) -> U p <= U (sub (free m) n) ->
  poolTier (add (poolTop m) n) = W 1 /\
  U (poolIndex (poolTop m)) + U (add n p) <= capacity m.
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
  split.
  - rewrite pool_slice_tier by lia. exact (proj1 Hot).
  - rewrite add_unsigned, Z.mod_small by (unfold wordModulus; lia). lia.
Qed.

Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl] in H.

Lemma finish_keeps k s sig t n :
  locals s 6 = add (poolTop (heap s)) n ->
  U (poolIndex (poolTop (heap s))) + U (add n (locals s 5)) <= capacity (heap s) ->
  step P (exec P k) finish s = Ok (sig,t) -> Keeps (heap s) (heap t).
Proof.
  intros Ptr Fit Run. unfold finish in Run. reduce_body Run.
  destruct (invoke P (exec P k) "nat_trim" [locals s 4;locals s 1] s)
    as [[vs mid]|err] eqn:First; reduce_body Run; [|discriminate].
  pose proof (proj1 (trim _ _ _ _ _ _ First)) as Equal. subst mid. reduce_body Run.
  match type of Run with
  | context [invoke _ _ "nat_trim" ?args ?midState] =>
    destruct (invoke P (exec P k) "nat_trim" args midState) as [[ws doneState]|err] eqn:Second;
      reduce_body Run; [|discriminate]
  end.
  pose proof (proj1 (trim _ _ _ _ _ _ Second)) as Same. subst doneState. reduce_body Run.
  destruct (bound (W 0) (words (heap s) (tier0 1))); reduce_body Run; [|discriminate].
  injection Run as _ End. subst t. cbn [heap setHeap setLoc].
  change (Keeps (heap s)
    (set64 (heap s) (tier0 1) (W 0) (add (locals s 6) (locals s 5)))).
  rewrite Ptr, add_assoc. exact (commit _ _ Fit).
Qed.

Local Opaque finish.
Lemma divide_keeps k s sig t n :
  locals s 14 = W 1 -> poolTier (locals s 6) = W 1 ->
  locals s 6 = add (poolTop (heap s)) n ->
  U (poolIndex (poolTop (heap s))) + U (add n (locals s 5)) <= capacity (heap s) ->
  step P (exec P k) divide s = Ok (sig,t) ->
  Keeps (heap s) (heap t).
Proof.
  intros Tier Base Ptr Fit Run.
  unfold divide in Run. do 3 rewrite <- runtime_sequence_associate in Run.
  change (step P (exec P k) (Seq loops finish) s = Ok (sig,t)) in Run.
  cbn [step] in Run.
  destruct (bind_ok Run) as [[out mid] [Sweep Tail]].
  destruct (loops_good k s out mid Sweep Tier Base)
    as (NormalStep & Loc & Top & Cap & Low). subst out.
  apply (chain _ (heap mid)).
  - intros Small Hot. split.
    + change (capacity (heap mid) < 1099511627776). rewrite Cap. exact Small.
    + split; [unfold High; rewrite Top, Cap; exact Hot|exact Low].
  - apply (finish_keeps k mid sig t n); [| |exact Tail].
    + rewrite (Loc 6%nat (or_intror (or_intror (or_intror (or_introl eq_refl))))),Top.
      exact Ptr.
    + rewrite (Loc 5%nat (or_intror (or_intror (or_introl eq_refl)))),Top,Cap. exact Fit.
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
  run P k "nat_divmod" [a;b;c;d] m = Ok (vs,t) -> Keeps m t.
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
    injection Body as _ End. subst u. exact (AguaLPendingScratchPool.refl m Small Hot).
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
      exact (divide_keeps j s sig u b (proj1 Hot) Tier eq_refl Fit Body Small Hot)
    end.
Qed.

Corollary invoke_divmod k a b c d s vs t :
  invoke P (exec P k) "nat_divmod" [a;b;c;d] s = Ok (vs,t) ->
  Keeps (heap s) (heap t).
Proof.
  rewrite invoke_from_run.
  destruct (run P k "nat_divmod" [a;b;c;d] (heap s)) as [[ws m]|err] eqn:Run;
    [|discriminate].
  intro Call. injection Call as _ End. subst t.
  exact (divmod _ _ _ _ _ _ _ _ Run).
Qed.

End AguaLPendingPoolDiv.
Print Assumptions AguaLPendingPoolDiv.divmod AguaLPendingPoolDiv.invoke_divmod.
