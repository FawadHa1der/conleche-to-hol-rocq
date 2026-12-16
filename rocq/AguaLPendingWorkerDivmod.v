(** Both successful reservation guards bound the quotient and remainder
    together. The zero-divisor branch runs only the read-only trim. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLRuntimeSequenceControl
  AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaPoolAddress AguaLArenaSlots AguaLArenaPromotionList AguaLFrontIdGet
  AguaLPendingScratchPool AguaLPendingPoolTrim AguaLPendingPoolDivStep
  AguaLPendingPoolDivLoops AguaLPendingPoolDiv AguaLPendingWorkerPoolPrefix
  AguaLPendingWorkerDivWindow AguaLPendingWorkerDivQuotient AguaLPendingWorkerLimbLoop
  AguaCheckerSourceProgram AguaCheckerSourcePart033.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLRuntimeSequenceControl
  AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaPoolAddress AguaLArenaSlots AguaLArenaPromotionList AguaLFrontIdGet
  AguaLPendingScratchPool AguaLPendingPoolTrim AguaLPendingPoolDivStep
  AguaLPendingPoolDivLoops AguaLPendingPoolDiv AguaLPendingWorkerDivWindow.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerDivmod.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque AguaCheckerSourceProgram exec invoke run ld64 W U add sub set64 bound.
Lemma allocation m n p : Upper m -> High m ->
  U n <= U (free m) -> U p <= U (sub (free m) n) ->
  Fits (poolTop m) n p.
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
  split; [exact (proj1 Hot)|lia].
Qed.

Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl] in H.

Lemma finish_prefix k s sig t base :
  step P (exec P k) finish s = Ok (sig,t) -> PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intro Run. unfold finish in Run. reduce_body Run.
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
  exact (AguaLPendingWorkerPoolPrefix.publish _ _ _).
Qed.

Lemma pad_code : zeroing = padding.
Proof. reflexivity. Qed.
Local Opaque finish outer zeroing.
Lemma divide_prefix k s sig t base n p :
  Fits base n p -> Init base n p s ->
  step P (exec P k) divide s = Ok (sig,t) -> PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intros Room Start Run. unfold divide in Run.
  destruct (AguaLPendingWorkerLimbLoop.sequential _ _ _ _ _ _ Run)
    as (out & u & First & Tail).
  rewrite pad_code in First.
  destruct (pad base n p k s out u Room Start First) as (Done & [Regs [_ Zero]] & Agree).
  specialize (Tail Done). cbn [step evalE bind] in Tail.
  destruct (bind_ok Tail) as [[st w] [Loop Last]].
  set (v := setLoc (setLoc u 12 (add (locals u 0) (locals u 1))) 13 (locals u 6)).
  assert (Ready : AguaLPendingWorkerDivQuotient.Cursor base n p v).
  { split;[exact Regs|]. change (U (locals u 7) <= U n /\
      U (locals u 6) + U (locals u 7) = U base + U n).
    destruct Regs as (_ & _ & _ & _ & _ & Address).
    rewrite Zero,zero_unsigned,Address,(proj2 (proj2 (slice _ _ _ Room))).
    pose proof (U_range n). lia. }
  destruct (AguaLPendingWorkerDivQuotient.outer base n p k v st w Room Ready Loop)
    as [Signal More]. subst st.
  exact (pool_prefix_transitive _ _ _ _ Agree
    (pool_prefix_transitive _ _ _ _ More (finish_prefix _ _ _ _ base Last))).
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
  PoolPrefixAgree m t (poolTop m).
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
    injection Body as _ End. subst u. apply pool_prefix_reflexive.
  - expand Body.
    destruct (U (sub (len64 m (tierA 0 (poolTier (poolTop m)))) (poolIndex (poolTop m))) <? U b)
      eqn:First; reduce_body Body; [discriminate|]. expand Body.
    lazymatch type of Body with
    | context [(?lhs <? ?rhs)%Z] =>
      destruct (lhs <? rhs)%Z eqn:Second; reduce_body Body; [discriminate Body|]
    end.
    expand Body.
    apply Z.ltb_ge in First. apply Z.ltb_ge in Second.
    pose proof (allocation m b (add d (W 1)) Small Hot First Second) as Space.
    match type of Body with
    | step _ _ _ ?s = _ =>
      apply (divide_prefix j s sig u (poolTop m) b (add d (W 1)) Space); [|exact Body]
    end.
    split; [|exact (conj Small eq_refl)].
    exact (conj (proj1 Hot) (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))))).
Qed.
End AguaLPendingWorkerDivmod.
