(** From ConLeche.Kernel on the observable terms to LeanPort on the
    original ones. No reduction, equality or inference rule is changed. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping.
From ConLeche Require Import SetTheory Syntax Denotes Semantics Kernel.
From Joint Require Import UniverseBridge ProductBoundary Continuation ConObserve TaggedTree.
Import ListNotations.
Set Implicit Arguments.

Definition eBottom := EForall (ESort LZero) (EBVar 0).
Definition eMark (e : Expr) := eObserve (ePred eBottom) e.

Fixpoint kernelObs (t : Tree) : Expr :=
  match t with
  | Bot => eMark eBottom
  | Leaf u => eMark (ESort (con u))
  | Arrow a b => eObserve (kernelObs a) (kernelObs b)
  end.

Section Inference.
Variable E : Env.

Local Definition everywhere (e : Expr) :=
  forall G, exists u, Infer E G e (ESort u).

Local Lemma all_sorts (u : Level) : everywhere (ESort u).
Proof. intro G. exists (LSucc u). apply Infer_sort. Qed.

Local Lemma all_pi (A B : Expr) :
  everywhere A -> everywhere B -> everywhere (EForall A B).
Proof.
  intros HA HB G. destruct (HA G) as [u Hu]. destruct (HB (A :: G)) as [v Hv].
  exists (LIMax u v). eapply Infer_pi; [exact Hu | apply Red_refl | exact Hv | apply Red_refl].
Qed.

Local Lemma all_pred (A : Expr) : everywhere A -> everywhere (ePred A).
Proof. intro H. apply all_pi; [exact H | apply all_sorts]. Qed.

Local Lemma all_obs (A B : Expr) :
  everywhere A -> everywhere B -> everywhere (eObserve A B).
Proof. intros HA HB. apply all_pi; [exact HA | now apply all_pred, all_pred]. Qed.

Local Lemma all_bottom : everywhere eBottom.
Proof.
  intro G. exists (LIMax (LSucc LZero) LZero).
  exact (@Infer_pi E G (ESort LZero) (EBVar 0) (ESort (LSucc LZero))
    (ESort LZero) (LSucc LZero) LZero
    (@Infer_sort E G LZero) (@Red_refl E G _)
    (@Infer_bvar E (ESort LZero :: G) 0 (ESort LZero) eq_refl) (@Red_refl E _ _)).
Qed.

Theorem kernelObs_infer (t : Tree) (G : list Expr) :
  exists u, Infer E G (kernelObs t) (ESort u).
Proof.
  revert G. change (everywhere (kernelObs t)).
  induction t as [|u | a IHa b IHb]; apply all_obs.
  - apply all_pred, all_bottom.
  - apply all_bottom.
  - apply all_pred, all_bottom.
  - apply all_sorts.
  - exact IHa.
  - exact IHb.
Qed.

End Inference.

Section Interpretation.
Context {V : Type} `{ST : SetTheory V}.
Variable E : Env.
Variable cval : Name -> (Name -> nat) -> V.

Lemma eBottom_interp (phi : Name -> nat) (rho : nat -> V) :
  interp cval E phi rho eBottom = empty.
Proof.
  change (piV (typeU 0) (fun x : V => x) = empty).
  eapply empty_fibre; [apply empty_mem_typeU | reflexivity].
Qed.

Lemma eTag_interp (phi : Name -> nat) (rho : nat -> V) :
  interp cval E phi rho (ePred eBottom) = unitSet.
Proof.
  change (predSpace (interp cval E phi rho eBottom) = unitSet).
  rewrite eBottom_interp. exact pred_empty.
Qed.

Theorem kernelObs_interp (t : Tree) (ls : list nat) (rho : nat -> V) :
  interp cval E (UniverseBridge.env ls) rho (kernelObs t) = treeValue ls t.
Proof.
  revert rho. induction t as [|u|a IHa b IHb]; intro rho;
    cbn [kernelObs treeValue]; try unfold eMark; unfold wrap; rewrite eObserve_interp.
  - rewrite eTag_interp. apply observe_exact. split; [reflexivity |].
    intros x _. apply eBottom_interp.
  - rewrite eTag_interp. apply observe_exact. split; [reflexivity |].
    intros x _. cbn [interp]. now rewrite con_eval.
  - apply observe_exact. split; [apply IHa |]. intros x _. apply IHb.
Qed.

End Interpretation.

Section Transfer.
Context {V : Type} `{ST : SetTheory V}.
Variable E : Env.
Variable M : EnvModel E.

Lemma kernelObs_ready (t : Tree) (phi : Name -> nat) (rho : nat -> V) :
  WellDenoted (em_cval M) E phi rho (kernelObs t) /\
  interp (em_cval M) E phi rho (kernelObs t) <> pt.
Proof.
  destruct (kernelObs_infer E t []) as [u Hu].
  pose proof (infer_sound E M phi [] _ _ Hu rho I) as [H _].
  split; [exact H |]. apply IsTy_ne_pt. destruct t; apply IsTy_piV.
Qed.

Theorem kernel_to_lean (L : VEnv) (U : nat) (G : list VExpr) (t s : Tree) :
  treeWF U t -> treeWF U s ->
  DefEq E [] (kernelObs t) (kernelObs s) ->
  VIsDefEq L U G (treeExpr t) (treeExpr s) (VSort (treeLevel t)).
Proof.
  intros Ht Hs He. apply (@tree_reflection V ST L U G t s); [exact Ht | exact Hs |].
  intro ls. set (rho := fun _ : nat => empty).
  destruct (kernelObs_ready t (UniverseBridge.env ls) rho) as [H1 H2].
  destruct (kernelObs_ready s (UniverseBridge.env ls) rho) as [H3 H4].
  pose proof (defeq_sound E M (UniverseBridge.env ls) [] _ _ He rho I H1 H3 H2 H4) as Hv.
  now rewrite !kernelObs_interp in Hv.
Qed.

End Transfer.

Print Assumptions kernelObs_infer.
Print Assumptions kernelObs_interp.
Print Assumptions kernelObs_ready.
Print Assumptions kernel_to_lean.

(** Empty environment specialization. Construct the model here so the
    result needs only a SetTheory instance. *)
Section Empty.
Context {V : Type} `{ST : SetTheory V}.

Local Definition trivial_model : EnvModel Env_empty.
Proof.
  refine (mkEnvModel Env_empty (fun _ _ => empty) _ _ _ _ _ _ _);
    intros; first [reflexivity | contradiction | discriminate].
Defined.

Theorem empty_kernel_to_lean (L : VEnv) (U : nat) (G : list VExpr) (t s : Tree) :
  treeWF U t -> treeWF U s ->
  DefEq Env_empty [] (kernelObs t) (kernelObs s) ->
  VIsDefEq L U G (treeExpr t) (treeExpr s) (VSort (treeLevel t)).
Proof. exact (@kernel_to_lean V ST Env_empty trivial_model L U G t s). Qed.
End Empty.

Print Assumptions empty_kernel_to_lean.
