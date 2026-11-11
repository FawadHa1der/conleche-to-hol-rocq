(** Successful source calls and read-only guard chains.  These facts use the
    actual fueled L interpreter; a stage contract is not an execution axiom. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Set Implicit Arguments.
Module AguaLStage.

Definition StageSpec p name (Pre : mem -> Prop)
    (Post : list word -> mem -> Prop) :=
  forall fuel s vs t,
    invoke p (exec p fuel) name [] s = Ok (vs,t) ->
    locals t = locals s /\ (Pre (heap s) -> Post vs (heap t)).

Lemma invoke_locals p k name args s vs t :
  invoke p k name args s = Ok (vs,t) -> locals t = locals s.
Proof.
  unfold invoke. destruct (lookup p name) as [fd|]; [|discriminate].
  destruct (k (body fd) (State (heap s) (localsInit args))) as [[r u]|e];
    cbn [bind]; intro H; inversion H; reflexivity.
Qed.

Lemma invoke_body p k name fd args s vs t : lookup p name = Some fd ->
  invoke p k name args s = Ok (vs,t) ->
  exists r u, k (body fd) (State (heap s) (localsInit args)) = Ok (r,u) /\
    vs = retVal r /\ t = State (heap u) (locals s).
Proof.
  intros Lookup; unfold invoke; rewrite Lookup.
  destruct (k (body fd) (State (heap s) (localsInit args))) as [[r u]|e] eqn:Run;
    cbn [bind]; intro H; [|discriminate].
  inversion H; subst; exists r,u; auto.
Qed.

Definition guard reason c := Ite c (Stop (Const reason)) Skip.
Definition guards reason conditions tail :=
  fold_right (fun c t => Seq (guard reason c) t) tail conditions.

Lemma guards_success p k reason conditions tail s r t :
  step p k (guards reason conditions tail) s = Ok (r,t) ->
  Forall (fun c => evalC c s = Ok false) conditions /\
  step p k tail s = Ok (r,t).
Proof.
  induction conditions as [|c cs IH]; cbn [guards fold_right]; intro Run.
  - split; [constructor|exact Run].
  - cbn [step guard] in Run.
    destruct (evalC c s) as [b|e] eqn:Condition; cbn [bind] in Run; [|discriminate].
    destruct b; cbn [step evalE bind] in Run; [discriminate|].
    destruct (IH Run) as [Rest Tail]; split; [constructor; assumption|exact Tail].
Qed.

Lemma guards_pass p k reason conditions tail s :
  Forall (fun c => evalC c s = Ok false) conditions ->
  step p k (guards reason conditions tail) s = step p k tail s.
Proof.
  intro Pass; induction Pass; cbn [guards fold_right]; [reflexivity|].
  cbn [step guard]; rewrite H; cbn [bind step]; exact IHPass.
Qed.

Print Assumptions guards_success.
End AguaLStage.
