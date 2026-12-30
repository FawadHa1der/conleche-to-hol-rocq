(** One fixed target context suffices. No weakening of the semantic world
    is used. To observe a product's body we transport the original typed
    judgment directly by the lifted substitution. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory.
From Reach Require Retract.
From Cancel Require Export Pi.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition Typed W := VIsDefEq model (arity W).
Definition Sub W G s t := VCtxSubstEq model (arity W) (target W) s t G.

Fixpoint Fits W (G : list VExpr) (s t : VSubst) : Prop :=
  match G with
  | [] => True
  | A :: G' =>
    let a := vsubst_tail s in
    let b := vsubst_tail t in
    Fits W G' a b /\
    (exists i, sortG W i (vsubst a A) (vsubst b A)) /\
    Mem W (vsubst a A) (s 0) (t 0)
  end.

Record Good W G s t : Prop := {
  sub_left : Sub W G s t;
  sub_right : Sub W G t s;
  fits : Fits W G s t
}.

Definition Observes W G e f A := forall s t, Good W G s t ->
  Mem W (vsubst s A) (vsubst s e) (vsubst t f) /\
  exists i, sortG W i (vsubst s A) (vsubst t A).

Section Fundamental.
Context {W : Site}.

Lemma substitute G s t e f A : Good W G s t -> Typed W G e f A ->
  eqw W (vsubst s e) (vsubst t f) (vsubst s A).
Proof.
  intros H L. exact (VIsDefEq_substDF Retract.wf (site_wf W) (sub_left H) L).
Qed.

Lemma substitute_type G s t A B u : Good W G s t -> Typed W G A B (VSort u) ->
  sw W (vsubst s A) (vsubst t B).
Proof. intros H L. exists u; exact (substitute H L). Qed.

Lemma good_cons G s t A x y i u : Good W G s t ->
  Typed W G A A (VSort u) ->
  sortG W i (vsubst s A) (vsubst t A) ->
  Term W (vsubst s A) x y ->
  Good W (A :: G) (vsubst_cons s x) (vsubst_cons t y).
Proof.
  intros E D M [X Y]. constructor.
  - exact (VCtxSubstEq_cons_explicit (sub_left E) D Y).
  - eapply VCtxSubstEq_cons_explicit; [exact (sub_right E)|exact D|].
    exact (VDF_defeqDF (substitute E D) (VDF_symm Y)).
  - split; [exact (fits E)|]. split; [exists i; exact M|exact X].
Qed.

Lemma fits_sym G s t : Fits W G s t -> Fits W G t s.
Proof.
  revert s t. induction G as [|A G IH]; intros s t; [exact (fun x => x)|].
  intros [E [[i D] T]]. split; [exact (IH _ _ E)|].
  split; [exists i; exact (sortG_sym D)|].
  apply (mem_eq D). eapply per_sym; [exact (mem_per D)|exact T].
Qed.

Lemma fits_left G s t : Fits W G s t -> Fits W G s s.
Proof.
  revert s t. induction G as [|A G IH]; intros s t; [exact (fun x => x)|].
  intros [E [[i D] T]]. split; [exact (IH _ _ E)|].
  split; [exists i; exact (sortG_left D)|exact (per_left (mem_per D) T)].
Qed.

Lemma good_left G s t : Good W G s t -> Good W G s s.
Proof.
  intros [H K X]; constructor; [exact (VCtxSubstEq_left H)|exact (VCtxSubstEq_left H)|
    exact (fits_left X)].
Qed.

Lemma good_sym G s t : Good W G s t -> Good W G t s.
Proof. intros [H K X]; constructor; [exact K|exact H|exact (fits_sym X)]. Qed.

Lemma good_right G s t : Good W G s t -> Good W G t t.
Proof. intros E; exact (good_left (good_sym E)). Qed.

Lemma good_lookup G i A : VLookup G i A -> Observes W G (VBVar i) (VBVar i) A.
Proof.
  intros H s t D. pose proof (fits D) as F. clear D. revert s t F.
  induction H; intros s t [E [D T]]; rewrite !vlift_vsubst.
  - split; assumption.
  - exact (IHVLookup _ _ E).
Qed.

(** The lifted substitution acts on arbitrary term bodies, in addition
    to the sort-valued bodies needed for product formation. *)
Lemma transport_term G s t A e f B u : Good W G s t ->
  Typed W G A A (VSort u) -> Typed W (A :: G) e f B ->
  VIsDefEq model (arity W) (vsubst s A :: target W)
    (vsubst (vsubst_lift s) e) (vsubst (vsubst_lift t) f)
    (vsubst (vsubst_lift s) B).
Proof.
  intros E D H.
  refine (VIsDefEq_substDF Retract.wf _
    (VCtxSubstEq_lift (VEnvWF_closed Retract.wf) (sub_left E) D) H).
  split; [exact (site_wf W)|]. exists u; exact (substitute (good_left E) D).
Qed.

Lemma transport_body G s t A B C u v : Good W G s t ->
  Typed W G A A (VSort u) -> Typed W (A :: G) B C (VSort v) ->
  VIsDefEq model (arity W) (vsubst s A :: target W)
    (vsubst (vsubst_lift s) B) (vsubst (vsubst_lift t) C) (VSort v).
Proof. intros E D H. exact (transport_term E D H). Qed.

Lemma supp_left G s t A B C u v : Good W G s t ->
  Typed W G A A (VSort u) -> Typed W (A :: G) B C (VSort v) ->
  supp W (vsubst s A) (vsubst (vsubst_lift s) B) (evaluates W v).
Proof.
  intros E D H. split.
  - split; [exact (site_wf W)|]. exists u; exact (substitute (good_left E) D).
  - exists v. split; [exact (VIsDefEq_refl_l (transport_body E D H))|reflexivity].
Qed.

Lemma supp_right G s t A A' B C u v : Good W G s t ->
  Typed W G A A' (VSort u) -> Typed W (A :: G) B C (VSort v) ->
  supp W (vsubst t A') (vsubst (vsubst_lift t) C) (evaluates W v).
Proof.
  intros E D H. split.
  - split; [exact (site_wf W)|]. exists u; exact (VIsDefEq_refl_r (substitute E D)).
  - exists v. split; [|reflexivity].
    exact (VIsDefEq_defeqDF_l (VEnvWF_closed Retract.wf) (substitute E D)
      (VIsDefEq_refl_r (transport_body E (VIsDefEq_refl_l D) H))).
Qed.

End Fundamental.

Print Assumptions substitute.
Print Assumptions substitute_type.
Print Assumptions good_cons.
Print Assumptions fits_sym.
Print Assumptions fits_left.
Print Assumptions good_left.
Print Assumptions good_sym.
Print Assumptions good_right.
Print Assumptions good_lookup.
Print Assumptions transport_term.
Print Assumptions transport_body.
Print Assumptions supp_left.
Print Assumptions supp_right.
