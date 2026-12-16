(** The real stk_pool loop copies a vector of level handles to a fresh
    segment of one physical pool tier. The two guards bound the entire
    interval before the first store. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinResources AguaLPendingPinPool
  AguaLArenaGrowthFrame AguaLFrontPoolRoom AguaLFrontPoolAppendFrame
  AguaLFrontStrPutPool AguaLFrontIdGet
  AguaCheckerSourceProgram AguaCheckerSourcePart048.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinResources AguaLPendingPinPool
  AguaLArenaGrowthFrame AguaLFrontPoolRoom AguaLFrontPoolAppendFrame
  AguaLFrontStrPutPool AguaLFrontIdGet.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinStack.
Local Notation P := AguaCheckerSourceProgram.

Lemma stack_code : lookup P "stk_pool" = Some AguaCheckerSourceFn1538.
Proof. reflexivity. Qed.
Definition copy :=
  (While (Compare AguaL.Ult (Var 3%nat) (Var 1%nat))
    (Seq (St64T 0%nat (Var 4%nat) (Binary BAdd (Var 5%nat) (Var 3%nat)) (Ld64 138%nat (Binary BAdd (Var 0%nat) (Var 3%nat)))) (Assign 3%nat (Binary BAdd (Var 3%nat) (Const (W 1)))))).
Lemma copy_body : body AguaCheckerSourceFn1538 =

    (Seq (Assign 2%nat (Ld64 1%nat (Const (W 0))))
    (Seq (Assign 4%nat (Binary BShr (Var 2%nat) (Const (W 40))))
    (Seq (Assign 5%nat (Binary BAnd (Var 2%nat) (Const (W 1099511627775))))
    (Seq (Ite (Compare AguaL.Ult (Len64T 0%nat (Var 4%nat)) (Var 5%nat)) (Stop (Const (W 0))) Skip)
    (Seq (Ite (Compare AguaL.Ult (Binary BSub (Len64T 0%nat (Var 4%nat)) (Var 5%nat)) (Var 1%nat)) (Stop (Const (W 0))) Skip)
    (Seq copy
    (Seq (St64 1%nat (Const (W 0)) (Binary BAdd (Var 2%nat) (Var 1%nat))) (Return [(Var 2%nat)])))))))).
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Lemma fits m n :
  PoolOK m ->
  (U (len64 m (tierA 0 (poolTier (poolTop m)))) <? U (poolIndex (poolTop m))) = false ->
  (U (sub (len64 m (tierA 0 (poolTier (poolTop m)))) (poolIndex (poolTop m))) <? U n) = false ->
  PoolRoom m (poolTop m) n.
Proof.
  intros OK Base Room. apply Z.ltb_ge in Base,Room.
  pose proof (pool_small_selected _ (poolTier (poolTop m)) (pool_ok_small m OK)) as Size.
  assert (Len : U (len64 m (tierA 0 (poolTier (poolTop m)))) =
    Z.of_nat (List.length (words m (tierA 0 (poolTier (poolTop m)))))).
  { unfold len64. rewrite U_W. apply Z.mod_small. unfold wordModulus. lia. }
  rewrite sub_unsigned,Z.mod_small in Room by
    (pose proof (U_range (poolIndex (poolTop m))); unfold wordModulus in *; lia).
  unfold PoolRoom. lia.
Qed.

Lemma loop k top s flag t :
  locals s 2%nat = top -> locals s 4%nat = poolTier top -> locals s 5%nat = poolIndex top ->
  U (poolIndex top) + U (locals s 1%nat) < wordModulus ->
  step P (exec P k) copy s = Ok (flag,t) ->
  flag = Normal /\ locals t 2%nat = top /\ locals t 1%nat = locals s 1%nat /\
  Tail top (heap s) (heap t).
Proof.
  revert s. induction k as [|k IH]; intros s Ptr Tier Base Room Body.
  all: unfold copy in Body; reduce_body Body.
  all: destruct (U (locals s 3%nat) <? U (locals s 1%nat)) eqn:Inside; reduce_body Body.
  2,4: injection Body as Signal Last; subst flag t; split; [reflexivity|];
       split; [exact Ptr|]; split; [reflexivity|]; split;
       [apply growth_frame_refl|intros;reflexivity].
  all: destruct (ld64 (heap s) (tier0 138) (add (locals s 0%nat) (locals s 3%nat)))
    as [v|err]; reduce_body Body; [|discriminate].
  all: rewrite Tier,Base in Body.
  all: destruct (bound (add (poolIndex top) (locals s 3%nat))
    (words (heap s) (tierA 0 (poolTier top)))); reduce_body Body; [|discriminate].
  - rewrite exec_zero in Body. discriminate.
  - rewrite exec_unroll in Body. apply Z.ltb_lt in Inside.
    pose proof (U_range (locals s 3%nat)). pose proof (U_range (poolIndex top)).
    assert (Fresh : U (poolIndex top) <= U (add (poolIndex top) (locals s 3%nat))).
    { rewrite add_unsigned,Z.mod_small by lia. lia. }
    pose proof (written top (heap s) _ v Fresh) as Write.
    match type of Body with
    | step _ _ _ ?mid = _ => specialize (IH mid)
    end.
    cbn [heap locals setHeap setLoc Nat.eqb] in IH.
    destruct (IH Ptr Tier Base Room Body) as (Done & Final & Size & Frame).
    exact (conj Done (conj Final (conj Size (chain _ _ _ _ Write Frame)))).
Qed.

Local Opaque copy.
Theorem stack x fuel s base n vs t :
  Current x (heap s) ->
  invoke P (exec P fuel) "stk_pool" [base;n] s = Ok (vs,t) ->
  Current x (heap t).
Proof.
  intros Live Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ stack_code Run)
    as (flag & last & Body & _ & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll,copy_body in Body.
  cbn [bind step evalC evalCmp evalE evalArgs heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in Body.
  destruct (ld64 (heap s) (tier0 1) (W 0)) as [ptr|err] eqn:Read;
    cbn [bind step evalC evalCmp evalE heap locals setLoc Nat.eqb] in Body; [|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Read) as Value.
  change (poolTop (heap s) = ptr) in Value. subst ptr.
  fold (poolTier (poolTop (heap s))) (poolIndex (poolTop (heap s))) in Body.
  reduce_body Body.
  set (m := heap s) in *.
  destruct (U (len64 m (tierA 0 (poolTier (poolTop m)))) <? U (poolIndex (poolTop m)))
    eqn:Base; reduce_body Body; [discriminate|].
  destruct (U (sub (len64 m (tierA 0 (poolTier (poolTop m)))) (poolIndex (poolTop m))) <? U n)
    eqn:Space; reduce_body Body; [discriminate|].
  pose proof (proj1 (proj1 Live)) as OK.
  pose proof (fits _ _ OK Base Space) as Room.
  assert (Limit : U (poolIndex (poolTop m)) + U n < wordModulus).
  { pose proof (pool_room_small _ _ _ (pool_ok_small _ OK) Room). unfold wordModulus. lia. }
  match type of Body with
  | context [step ?p ?e copy ?mid] =>
      destruct (step p e copy mid) as [[r after]|err] eqn:Walk; cbn [bind] in Body; [|discriminate];
      destruct (loop k (poolTop m) mid r after eq_refl eq_refl eq_refl Limit Walk)
        as (Done & Ptr & N & Frame)
  end.
  subst r. reduce_body Body.
  change (locals after 1%nat = n) in N. rewrite Ptr,N in Body.
  destruct (bound (W 0) (words (heap after) (tier0 1))); reduce_body Body; [|discriminate].
  injection Body as Signal Last. subst last t.
  exact (finish _ _ _ _ Live Room Frame).
Qed.

End AguaLPendingPinStack.
Print Assumptions AguaLPendingPinStack.fits
  AguaLPendingPinStack.loop
  AguaLPendingPinStack.stack.
