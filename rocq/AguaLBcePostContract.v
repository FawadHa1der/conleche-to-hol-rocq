(** The forward-analysis invariant needed at sequential, branch, loop and
    call boundaries. It describes source results, not compiler execution. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBce AguaLBceFacts AguaLBceOperations AguaLBceLoads AguaLBceState.
Import ListNotations X64Words AguaLBce AguaLBceFacts AguaLBceOperations AguaLBceLoads AguaLBceState.
Set Implicit Arguments.
Module AguaLBcePostContract.
Record PostOk fa s r l l' : Prop := {
  post_sizes : SameSizes l l';
  post_locals : forall y,~In y (writes s) -> AguaL.locals l' y=AguaL.locals l y;
  post_facts : r=AguaL.Normal -> FHolds (postF (Some fa) s) l';
  post_break : r=AguaL.Broke -> hasBrk s=true
}.
Definition FSound run := forall s l fa r l',run s l=AguaL.Ok (r,l') -> Holds fa l -> PostOk fa s r l l'.
Theorem post_store fa s l l' f :
  (forall y,AguaL.locals l' y=AguaL.locals l y) -> SameSizes l l' ->
  postF (Some fa) s=Some f -> Holds f l -> PostOk fa s AguaL.Normal l l'.
Proof.
  intros Loc Sizes Post H; constructor; [exact Sizes|intros; apply Loc| |discriminate].
  intros _; rewrite Post; cbn [FHolds]; eapply holds_memOnly; eauto.
Qed.
Theorem post_same fa s l l' : Holds fa l ->
  (forall y,AguaL.locals l' y=AguaL.locals l y) -> SameSizes l l' ->
  postF (Some fa) s=Some fa -> PostOk fa s AguaL.Normal l l'.
Proof. intros H Loc Sizes Post; eapply post_store; eauto. Qed.
Theorem invoke_sizes p k f vs rs l l' : FSound k ->
  AguaL.invoke p k f vs l=AguaL.Ok (rs,l') ->
  (forall y,AguaL.locals l' y=AguaL.locals l y) /\ SameSizes l l'.
Proof.
  intros K E; unfold AguaL.invoke in E; destruct (AguaL.lookup p f) as [fd|] eqn:Lookup; [|discriminate].
  destruct (bind_ok E) as [[sig next] [Call Ret]]; inversion Ret; subst rs l'.
  split; [reflexivity|].
  exact (post_sizes (K (AguaL.body fd) (AguaL.State (AguaL.heap l) (AguaL.localsInit vs)) empty
    sig next Call (holds_empty _))).
Qed.
Lemma outside_left A (x : A) a b : ~In x (a++b) -> ~In x a.
Proof. intros Not Member; apply Not,in_or_app; left; exact Member. Qed.
Lemma outside_right A (x : A) a b : ~In x (a++b) -> ~In x b.
Proof. intros Not Member; apply Not,in_or_app; right; exact Member. Qed.
Theorem fsound_post run fa s l l' : FSound run -> FHolds fa l ->
  run s l=AguaL.Ok (AguaL.Normal,l') -> FHolds (postF fa s) l'.
Proof. destruct fa; [|contradiction]; intros Sound H E; exact (post_facts (Sound s l f _ l' E H) eq_refl). Qed.
Print Assumptions invoke_sizes.
End AguaLBcePostContract.
