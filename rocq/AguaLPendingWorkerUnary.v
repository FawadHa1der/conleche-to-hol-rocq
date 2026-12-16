(** The unary literals first publish the limb one. The next successful
    binary call publishes its returned length. The final intern_lit
    therefore receives an allocated slice. Retain the real subcalls
    so the high-row frame can be established independently. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceState
  AguaLArenaMemory AguaLArenaSlots AguaLArenaSchemaArrays AguaLArenaPoolPrefix
  AguaLProtectedControlCell AguaLArenaPoolAddress AguaLArenaPool AguaLArenaPromotionList AguaLFrontIdGet
  AguaLEnvPromoteCv AguaLPendingScratchPool AguaLPendingPoolLists AguaLPendingPoolSucc AguaLPendingWorkerLimb AguaLPendingWorkerPoolPrefix
  AguaCheckerSourceProgram AguaCheckerSourcePart032 AguaCheckerSourcePart034
  AguaCheckerSourcePart035.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceState
  AguaLArenaMemory AguaLArenaSlots AguaLArenaSchemaArrays AguaLArenaPoolPrefix
  AguaLProtectedControlCell AguaLArenaPoolAddress AguaLArenaPool AguaLArenaPromotionList AguaLFrontIdGet
  AguaLPendingScratchPool AguaLPendingPoolSucc.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerUnary.
Local Notation P := AguaCheckerSourceProgram.
Local Lemma plus x y : evalBin BAdd x y = add x y.
Proof. reflexivity. Qed.
Local Lemma shifted x : evalBin BShr x (W 40) = poolTier x.
Proof. reflexivity. Qed.
Local Lemma masked x : evalBin BAnd x (W 1099511627775) = poolIndex x.
Proof. reflexivity. Qed.
Local Lemma tier1 : tierA 0 (W 1) = Tiered 0 true.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke run ld64 W U add set64 len64
  poolTier poolIndex.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl negb] in H;
  repeat rewrite plus in H; repeat rewrite shifted in H; repeat rewrite masked in H.


Definition initial m :=
  set64 (poolStore m (poolTop m) (W 1)) (tier0 1) (W 0) (add (poolTop m) (W 1)).
Definition Trace op a b m t :=
  exists h n k' ws,
    PoolPrefixAgree m h (poolTop m) /\
    U (poolTop h) = U (poolTop m) + 1 + U n /\
    U (add (poolTop m) (W 1)) = U (poolTop m) + 1 /\
    run P k' "intern_lit" [add (poolTop m) (W 1);n] h = Ok (ws,t) /\
    exists q rs, run P q op [a;b;poolTop m;W 1] (initial m) = Ok (rs,h).

Lemma first m : Upper m -> High m ->
  bound (poolIndex (poolTop m)) (words m (tierA 0 (poolTier (poolTop m)))) = true ->
  bound (W 0) (words (poolStore m (poolTop m) (W 1)) (tier0 1)) = true ->
  poolTop (initial m) = add (poolTop m) (W 1) /\
  U (add (poolTop m) (W 1)) = U (poolTop m) + 1.
Proof.
  intros Small Hot Room Slot. split.
  - unfold poolTop at 1. unfold initial.
    rewrite read_word_set64,tier_eq_refl,X64Words.eqb_refl,Slot. reflexivity.
  - rewrite (proj1 Hot),tier1 in Room. unfold bound in Room. apply Z.ltb_lt in Room.
    change (U (poolIndex (poolTop m)) < capacity m) in Room.
    change (capacity m < 1099511627776) in Small.
    assert (Fits : U (poolIndex (poolTop m)) + U (W 1) < 1099511627776)
      by (rewrite one_unsigned;lia).
    rewrite (pool_slice_add_unsigned _ _ Fits),one_unsigned. reflexivity.
Qed.

Local Opaque bound.
Lemma lift op name a b m t k ws h q rs :
  AguaLPendingWorkerLimb.Shape op name ->
  Upper m -> High m ->
  bound (poolIndex (poolTop m)) (words m (tierA 0 (poolTier (poolTop m)))) = true ->
  bound (W 0) (words (poolStore m (poolTop m) (W 1)) (tier0 1)) = true ->
  run P k name [a;b;poolTop m;W 1] (initial m) = Ok (ws,h) ->
  run P q "intern_lit" [add (poolTop m) (W 1);hd (W 0) ws] h = Ok (rs,t) ->
  Trace name a b m t.
Proof.
  intros Form Small Hot Room Slot Bin Intern.
  destruct (first _ Small Hot Room Slot) as [Top Next].
  pose proof (single m _ (W 1) Hot Room eq_refl Small Hot) as [Upper1 [High1 _]].
  destruct (AguaLPendingWorkerLimb.binary _ _ _ _ _ _ _ _ _ _ Form Bin Upper1 High1)
    as [Agree Final].
  rewrite Top,Next in Final. exists h,(hd (W 0) ws),q,rs.
  split.
  - apply (pool_prefix_transitive m (initial m) h _ (AguaLPendingWorkerPoolPrefix.single m _ _ Hot)).
    intros i Before. apply Agree. rewrite Top,Next. lia.
  - exact (conj Final (conj Next (conj Intern (ex_intro _ k (ex_intro _ ws Bin))))).
Qed.

Lemma nat_add_lit k a b c d m vs t :
  run P k "nat_add_lit" [a;b;c;d] m = Ok (vs,t) ->
  exists q ws h rs, run P q "nat_add" [a;b;c;d] m = Ok (ws,h) /\
    run P q "intern_lit" [poolTop m;hd (W 0) ws] h = Ok (rs,t).
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ add_code (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
    as (r & last & Body & _ & Last). destruct k as [|k]; [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn1055] in Body. reduce_body Body.
  destruct (ld64 m (tier0 1) (W 0)) as [base|err] eqn:Read; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. reduce_body Body.
  destruct (run P k "nat_add" [a;b;c;d] m) as [[ws mid]|err] eqn:Add;
    reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. reduce_body Body.
  destruct (run P k "intern_lit" [base;hd (W 0) ws] mid) as [[rs out]|err] eqn:Intern;
    reduce_body Body; [|discriminate].
  injection Body as R End. subst last. injection Last as Eq. subst t.
  pose proof (front_id_ld64 _ _ _ _ Read) as Top. change (poolTop m = base) in Top.
  subst base. exists k,ws,mid,rs. exact (conj Add Intern).
Qed.

Theorem succ k a b m vs t :
  run P k "nat_succ_lit" [a;b] m = Ok (vs,t) ->
  Upper m -> High m -> Trace "nat_add" a b m t.
Proof.
  intros Run Small Hot.
  destruct (@invoke_body _ _ _ _ _ _ _ _ succ_code (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
    as (r & last & Body & _ & Last). destruct k as [|k]; [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn1120] in Body. reduce_body Body.
  destruct (ld64 m (tier0 1) (W 0)) as [base|err] eqn:Read; reduce_body Body; [|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Read) as Top. change (poolTop m = base) in Top. subst base.
  destruct (U (len64 m (tierA 0 (poolTier (poolTop m)))) <=? U (poolIndex (poolTop m)));
    reduce_body Body; [discriminate|].
  destruct (bound (poolIndex (poolTop m)) (words m (tierA 0 (poolTier (poolTop m))))) eqn:Room;
    reduce_body Body; [|discriminate].
  set (mid := set64 m (tierA 0 (poolTier (poolTop m))) (poolIndex (poolTop m)) (W 1)) in *.
  destruct (bound (W 0) (words mid (tier0 1))) eqn:Slot; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. reduce_body Body.
  set (m1 := set64 mid (tier0 1) (W 0) (add (poolTop m) (W 1))) in *.
  destruct (run P k "nat_add_lit" [a;b;poolTop m;W 1] m1) as [[rs out]|err] eqn:Add;
    reduce_body Body; [|discriminate].
  injection Body as R End. subst last. injection Last as Eq. subst t.
  destruct (nat_add_lit _ _ _ _ _ _ _ _ Add) as (q & ws & h & ys & Bin & Intern).
  destruct (first _ Small Hot Room Slot) as [Before Next].
  change (poolTop m1 = add (poolTop m) (W 1)) in Before. rewrite Before in Intern.
  exact (lift _ _ _ _ _ _ _ _ _ _ _ AguaLPendingWorkerLimb.addition Small Hot Room Slot Bin Intern).
Qed.

Theorem pred k a b m vs t :
  run P k "nat_pred_lit" [a;b] m = Ok (vs,t) ->
  Upper m -> High m -> Trace "nat_sub" a b m t.
Proof.
  intros Run Small Hot.
  destruct (@invoke_body _ _ _ _ _ _ _ _ pred_code (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
    as (r & last & Body & _ & Last). destruct k as [|k]; [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn1113] in Body. reduce_body Body.
  destruct (ld64 m (tier0 1) (W 0)) as [base|err] eqn:Read; reduce_body Body; [|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Read) as Top. change (poolTop m = base) in Top. subst base.
  destruct (U (len64 m (tierA 0 (poolTier (poolTop m)))) <=? U (poolIndex (poolTop m)));
    reduce_body Body; [discriminate|].
  destruct (bound (poolIndex (poolTop m)) (words m (tierA 0 (poolTier (poolTop m))))) eqn:Room;
    reduce_body Body; [|discriminate].
  set (mid := set64 m (tierA 0 (poolTier (poolTop m))) (poolIndex (poolTop m)) (W 1)) in *.
  destruct (bound (W 0) (words mid (tier0 1))) eqn:Slot; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. reduce_body Body.
  set (m1 := set64 mid (tier0 1) (W 0) (add (poolTop m) (W 1))) in *.
  destruct (run P k "nat_sub" [a;b;poolTop m;W 1] m1) as [[ws m2]|err] eqn:Sub;
    reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. reduce_body Body.
  destruct (run P k "intern_lit" [add (poolTop m) (W 1);hd (W 0) ws] m2)
    as [[rs out]|err] eqn:Intern; reduce_body Body; [|discriminate].
  injection Body as R End. subst last. injection Last as Eq. subst t.
  exact (lift _ _ _ _ _ _ _ _ _ _ _ AguaLPendingWorkerLimb.subtraction Small Hot Room Slot Sub Intern).
Qed.

Theorem prefix op a b m t : Trace op a b m t ->
  PoolPrefixAgree m t (poolTop m) /\ U (poolTop m) < U (poolTop t).
Proof.
  intros (h & n & q & ws & Agree & Next & _ & Intern & _). split.
  - exact (pool_prefix_transitive m h t _ Agree
      (AguaLPendingWorkerPoolPrefix.read _ "intern_lit" _ _ _ _ _ eq_refl Intern)).
  - pose proof (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Intern) as Call.
    pose proof (call_control_preserved _ AguaLPendingPoolLists.readers P q "intern_lit" _ _ _ _
      (control_program_closed _ _ _ (proj2 AguaLPendingPoolLists.checked)) eq_refl Call) as Top.
    change (poolTop t = poolTop h) in Top. rewrite Top,Next. pose proof (U_range n). lia.
Qed.
End AguaLPendingWorkerUnary.
