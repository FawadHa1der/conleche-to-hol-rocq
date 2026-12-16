(** Both successor and predecessor first allocate the single limb 1
    and advance the active cursor. Follow the actual arithmetic and
    interning calls after that store. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceState
  AguaLArenaMemory AguaLArenaPool AguaLArenaPromotionList AguaLFrontIdGet
  AguaLEnvPromoteCv AguaLPendingScratchPool AguaLPendingPoolLists AguaLPendingPoolAdd
  AguaCheckerSourceProgram AguaCheckerSourcePart032 AguaCheckerSourcePart034
  AguaCheckerSourcePart035.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceState
  AguaLArenaMemory AguaLArenaPool AguaLArenaPromotionList AguaLFrontIdGet
  AguaLPendingScratchPool.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPoolSucc.
Local Notation P := AguaCheckerSourceProgram.
Lemma add_code : lookup P "nat_add_lit" = Some AguaCheckerSourceFn1055.
Proof. reflexivity. Qed.
Lemma pred_code : lookup P "nat_pred_lit" = Some AguaCheckerSourceFn1113.
Proof. reflexivity. Qed.
Lemma succ_code : lookup P "nat_succ_lit" = Some AguaCheckerSourceFn1120.
Proof. reflexivity. Qed.

Local Lemma plus x y : evalBin BAdd x y = add x y.
Proof. reflexivity. Qed.
Local Lemma shifted x : evalBin BShr x (W 40) = poolTier x.
Proof. reflexivity. Qed.
Local Lemma masked x : evalBin BAnd x (W 1099511627775) = poolIndex x.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke run ld64 W U add set64 len64
  bound poolTier poolIndex.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl negb] in H;
  repeat rewrite plus in H; repeat rewrite shifted in H; repeat rewrite masked in H.

Lemma nat_add_lit k a b c d m vs t :
  run P k "nat_add_lit" [a;b;c;d] m = Ok (vs,t) -> Keeps m t.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ add_code (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
    as (r & last & Body & _ & Last). destruct k as [|k]; [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn1055] in Body. reduce_body Body.
  destruct (ld64 m (tier0 1) (W 0)) as [base|err]; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. reduce_body Body.
  destruct (run P k "nat_add" [a;b;c;d] m) as [[ws mid]|err] eqn:Add;
    reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. reduce_body Body.
  destruct (run P k "intern_lit" [base;hd (W 0) ws] mid) as [[rs out]|err] eqn:Intern;
    reduce_body Body; [|discriminate].
  injection Body as R End. subst last. injection Last as Eq. subst t.
  exact (chain m mid out (AguaLPendingPoolAdd.nat_add _ _ _ _ _ _ _ _ Add)
    (AguaLPendingPoolLists.reader _ "intern_lit" _ _ _ _ eq_refl Intern)).
Qed.

Theorem nat_succ_lit k a b m vs t :
  run P k "nat_succ_lit" [a;b] m = Ok (vs,t) -> Keeps m t.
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
  destruct (bound (W 0) (words mid (tier0 1))); reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. reduce_body Body.
  set (m1 := set64 mid (tier0 1) (W 0) (add (poolTop m) (W 1))) in *.
  destruct (run P k "nat_add_lit" [a;b;poolTop m;W 1] m1) as [[rs out]|err] eqn:Add;
    reduce_body Body; [|discriminate].
  injection Body as R End. subst last. injection Last as Eq. subst t.
  exact (chain m m1 out (single m _ (W 1) Hot Room eq_refl)
    (nat_add_lit _ _ _ _ _ _ _ _ Add) Small Hot).
Qed.

Theorem nat_pred_lit k a b m vs t :
  run P k "nat_pred_lit" [a;b] m = Ok (vs,t) -> Keeps m t.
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
  destruct (bound (W 0) (words mid (tier0 1))); reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. reduce_body Body.
  set (m1 := set64 mid (tier0 1) (W 0) (add (poolTop m) (W 1))) in *.
  destruct (run P k "nat_sub" [a;b;poolTop m;W 1] m1) as [[ws m2]|err] eqn:Sub;
    reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. reduce_body Body.
  destruct (run P k "intern_lit" [add (poolTop m) (W 1);hd (W 0) ws] m2)
    as [[rs out]|err] eqn:Intern; reduce_body Body; [|discriminate].
  injection Body as R End. subst last. injection Last as Eq. subst t.
  exact (chain m m1 out (single m _ (W 1) Hot Room eq_refl)
    (chain m1 m2 out (AguaLPendingPoolAdd.nat_sub _ _ _ _ _ _ _ _ Sub)
      (AguaLPendingPoolLists.reader _ "intern_lit" _ _ _ _ eq_refl Intern)) Small Hot).
Qed.
End AguaLPendingPoolSucc.
Print Assumptions AguaLPendingPoolSucc.nat_add_lit AguaLPendingPoolSucc.nat_succ_lit
  AguaLPendingPoolSucc.nat_pred_lit.
