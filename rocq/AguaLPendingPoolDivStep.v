(** The mutating division primitives use the tier of their first
    argument. They preserve the cursor, the high-pool capacity and
    the entire low pool. They need not preserve any scratch words. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaPool AguaLArenaPromotionList AguaLEnvPromoteCv
  AguaLPendingScratchPool AguaLPendingPoolLoop
  AguaCheckerSourceProgram AguaCheckerSourcePart013.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaPool AguaLArenaPromotionList AguaLEnvPromoteCv
  AguaLPendingScratchPool AguaLPendingPoolLoop.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPoolDivStep.
Local Notation P := AguaCheckerSourceProgram.

Definition Frame m t :=
  poolTop t = poolTop m /\ capacity t = capacity m /\
  words t (tier0 0) = words m (tier0 0).

Lemma compose m t u : Frame m t -> Frame t u -> Frame m u.
Proof.
  intros (A & B & C) (D & E & F).
  exact (conj (eq_trans D A) (conj (eq_trans E B) (eq_trans F C))).
Qed.

Definition sweep fd :=
  match body fd with Seq _ (Seq _ (Seq c _)) => c | _ => Skip end.
Definition limbBody c := Seq (Assign 8 (Binary BShr (Var 0) (Const (W 40))))
  (Seq (Assign 9 (Binary BAnd (Var 0) (Const (W 1099511627775))))
    (Seq c (Return [Var 5]))).
Definition shlLoop :=
  match body AguaCheckerSourceFn0438 with
  | Seq _ (Seq _ (Seq _ (Seq c _))) => c | _ => Skip end.
Definition shlBody c := Seq (Assign 6 (Binary BShr (Var 0) (Const (W 40))))
  (Seq (Assign 7 (Binary BAnd (Var 0) (Const (W 1099511627775))))
    (Seq (Assign 4 (Var 2)) (Seq c (Return [Var 4])))).

Lemma add_code :
  lookup P "div_add" = Some (FunDecl 4 10 (limbBody (sweep AguaCheckerSourceFn0425))).
Proof. reflexivity. Qed.
Lemma sub_code :
  lookup P "div_sub" = Some (FunDecl 4 10 (limbBody (sweep AguaCheckerSourceFn0440))).
Proof. reflexivity. Qed.
Lemma shl_code : lookup P "div_shl1" = Some (FunDecl 3 8 (shlBody shlLoop)).
Proof. reflexivity. Qed.
Lemma step_code : lookup P "div_step" = Some AguaCheckerSourceFn0439.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram run invoke exec W U.
Lemma opened k name args m vs t fd :
  lookup P name = Some fd -> run P k name args m = Ok (vs,t) ->
  exists j sig u, step P (exec P j) (body fd) (State m (localsInit args)) = Ok (sig,u) /\
    heap u = t.
Proof.
  intros Code Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ Code (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
    as (sig & u & Body & _ & Last).
  destruct k as [|j]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. exists j,sig,u. split; [exact Body|].
  exact (eq_sym (f_equal heap Last)).
Qed.

Lemma sweep_return k r c i s sig t :
  compatible r [] c = true -> locals s r = W 1 ->
  step P (exec P k) (Seq c (Return [Var i])) s = Ok (sig,t) ->
  Frame (heap s) (heap t).
Proof.
  intros Code Tier Body. cbn [step] in Body.
  destruct (bind_ok Body) as [[st u] [Run End]].
  destruct (loop k r [] c s st u Run Code Tier) as [NormalStep [_ FrameOK]].
  subst st. cbn [step evalArgs evalE bind] in End. injection End as _ Final.
  subst t. exact FrameOK.
Qed.

Lemma limbs k f a b c d m vs t chunk :
  lookup P f = Some (FunDecl 4 10 (limbBody chunk)) ->
  compatible 8 [] chunk = true -> poolTier a = W 1 ->
  run P k f [a;b;c;d] m = Ok (vs,t) -> Frame m t.
Proof.
  intros Code Clean Tier Call.
  destruct (opened _ _ _ _ _ _ _ Code Call) as (j & st & u & Body & Last). subst t.
  cbn [body limbBody step evalE bind] in Body.
  exact (sweep_return j 8 chunk 5
    (setLoc (setLoc (State m (localsInit [a;b;c;d])) 8 (poolTier a)) 9 (poolIndex a))
    st u Clean Tier Body).
Qed.

Lemma div_add k a b c d m vs t :
  poolTier a = W 1 -> run P k "div_add" [a;b;c;d] m = Ok (vs,t) -> Frame m t.
Proof. exact (limbs k "div_add" a b c d m vs t (sweep AguaCheckerSourceFn0425) add_code eq_refl). Qed.

Lemma div_sub k a b c d m vs t :
  poolTier a = W 1 -> run P k "div_sub" [a;b;c;d] m = Ok (vs,t) -> Frame m t.
Proof. exact (limbs k "div_sub" a b c d m vs t (sweep AguaCheckerSourceFn0440) sub_code eq_refl). Qed.

Lemma div_shl1 k a b c m vs t :
  poolTier a = W 1 -> run P k "div_shl1" [a;b;c] m = Ok (vs,t) -> Frame m t.
Proof.
  intros Tier Call.
  destruct (opened _ _ _ _ _ _ _ shl_code Call) as (j & st & u & Body & Last). subst t.
  cbn [body shlBody step evalE bind] in Body.
  exact (sweep_return j 6 shlLoop 4
    (setLoc (setLoc (setLoc (State m (localsInit [a;b;c])) 6 (poolTier a)) 7 (poolIndex a)) 4 c)
    st u eq_refl Tier Body).
Qed.

Local Ltac reduce_calls H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl] in H.
Theorem div_step k a b c d bit m vs t :
  poolTier a = W 1 -> run P k "div_step" [a;b;c;d;bit] m = Ok (vs,t) -> Frame m t.
Proof.
  intros Tier Call.
  destruct (opened _ _ _ _ _ _ _ step_code Call) as (j & st & u & Body & Last). subst t.
  cbn [body AguaCheckerSourceFn0439] in Body. reduce_calls Body.
  rewrite invoke_from_run in Body. reduce_calls Body.
  destruct (run P j "div_shl1" [a;b;bit] m) as [[ws m1]|err] eqn:Shift;
    reduce_calls Body; [|discriminate].
  rewrite invoke_from_run in Body. reduce_calls Body.
  destruct (run P j "div_sub" [a;b;c;d] m1) as [[ys m2]|err] eqn:Sub;
    reduce_calls Body; [|discriminate].
  pose proof (compose _ _ _ (div_shl1 _ _ _ _ _ _ _ Tier Shift)
    (div_sub _ _ _ _ _ _ _ _ Tier Sub)) as Both.
  destruct (X64Words.eqb (hd (W 0) ys) (W 0)); cbn [negb] in Body; reduce_calls Body.
  - injection Body as _ End. subst u. exact Both.
  - rewrite invoke_from_run in Body. reduce_calls Body.
    destruct (run P j "div_add" [a;b;c;d] m2) as [[zs m3]|err] eqn:Add;
      reduce_calls Body; [|discriminate].
    injection Body as _ End. subst u.
    exact (compose _ _ _ Both (div_add _ _ _ _ _ _ _ _ Tier Add)).
Qed.

End AguaLPendingPoolDivStep.
Print Assumptions AguaLPendingPoolDivStep.div_step.
