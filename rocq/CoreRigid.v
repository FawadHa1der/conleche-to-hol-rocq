(** Syntactic rigidity of the actual source reduction knot. Infer-only
    hereditary claims depend on this: a syntactic Pi can never normalize to
    a different type. Fuel errors remain errors throughout the argument. *)
From Stdlib Require Import Bool.Bool.
From ConLeche Require Import Syntax BlockInstall CoreNative CoreReduction CoreKnot.
Unset Implicit Arguments.
Module CoreRigid.
Import BlockInstallation CoreReduction CoreKnot.
Local Opaque whnfLoopFuel.
Definition rigid e := match e with ESort _ | ELam _ _ | EForall _ _ => true | _ => false end.
Lemma core_body : forall mode r env cheap depth e,
  rigid e = true -> whnfCoreBody mode r env cheap depth e = ret e.
Proof. intros; destruct e; try discriminate; reflexivity. Qed.
Lemma native_none : forall r env depth e,
  rigid e = true -> CoreNative.reduceNat (checkerOps r) env depth e = ret None.
Proof. intros; destruct e; try discriminate; reflexivity. Qed.
Lemma delta_none : forall env e, rigid e = true -> unfoldDefinition env e = None.
Proof. intros; destruct e; try discriminate; reflexivity. Qed.
Theorem core_rigid : forall mode fuel env cheap depth e,
  rigid e = true -> whnfCore (pureKnot mode fuel) cheap env depth e =
    match fuel with 0 => fail Internal CoreWhnfLoopFuel | S _ => ret e end.
Proof.
  intros mode [|fuel] env cheap depth e hr; [reflexivity|apply core_body; exact hr].
Qed.
Lemma loop_rigid : forall mode fuel env depth budget e out,
  rigid e = true -> whnfLoop (pureKnot mode fuel) env depth budget e = ret out -> out=e.
Proof.
  intros mode fuel env depth [|budget] e out hr h; [discriminate|].
  cbn [whnfLoop] in h; unfold whnfStep in h.
  rewrite core_rigid in h by exact hr.
  destruct fuel; [discriminate|].
  cbn [bind ret] in h; rewrite native_none in h by exact hr.
  cbn [bind ret] in h; rewrite delta_none in h by exact hr.
  inversion h; reflexivity.
Qed.
Theorem whnf_rigid : forall mode fuel env depth e out,
  rigid e = true -> whnf (pureKnot mode fuel) env depth e = ret out -> out=e.
Proof.
  intros mode [|fuel] env depth e out hr h; [discriminate|].
  change (whnfBody (pureKnot mode fuel) env depth e = ret out) in h.
  exact (@loop_rigid mode fuel env depth whnfLoopFuel e out hr h).
Qed.
Theorem whnfCore_rigid : forall mode fuel env cheap depth e out,
  rigid e = true -> whnfCore (pureKnot mode fuel) cheap env depth e = ret out -> out=e.
Proof.
  intros; rewrite core_rigid in H0 by assumption; destruct fuel; inversion H0; reflexivity.
Qed.
Theorem whnf_forall : forall mode fuel env depth A B out,
  whnf (pureKnot mode fuel) env depth (EForall A B) = ret out -> out=EForall A B.
Proof. intros; eapply whnf_rigid; [reflexivity|eassumption]. Qed.
End CoreRigid.
Print Assumptions CoreRigid.whnf_rigid.
Print Assumptions CoreRigid.whnf_forall.
