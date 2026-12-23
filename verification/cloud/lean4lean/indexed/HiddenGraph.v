(** Hidden elimination makes all propositions equal when the
    target can be positive. It still does not force all inhabitants
    of every small type to agree. The empty graph is the sole
    proposition and its sole proof. Positive sorts keep their
    ordinary graph observations. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  EnvDeclTheory InjectivityPreservation.
From Joint Require Import Singleton Spectrum SparseGraph SparseUniverse
  SparseEval ConstantGraph PromoteGraph HiddenDecl.
From Joint Require SparseSound.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition empty : Val := fun _ => False.
Definition rank i := match i with 0 => empty | S _ => U 0 i end.
Definition sorts u := rank (vlevel_eval [] u).

Lemma empty_only X : El empty X -> eqv empty X.
Proof. intros [sub _] t. split; [contradiction|apply sub]. Qed.

Lemma as_sparse i X : El (rank i) X -> El (U 0 i) X.
Proof.
  destruct i; [|auto]. intro h.
  exact (El_congr (eqv_refl _) (empty_only h) (SparseSound.empty_el _)).
Qed.

Lemma rank_product i j A B :
  El (rank i) A -> (forall x, El A x -> El (rank j) (B x)) ->
  El (rank (vlevel_imax_nat i j)) (pi A B).
Proof.
  intros a b. destruct j as [|j].
  - assert (e : eqv empty (pi A B)).
    { intros [|[|s|F t]|]; split; try contradiction.
      intros [_ h]. exact (proj1 (b _ (C_el A F)) (ty t) h). }
    exact (El_congr (eqv_refl _) e (SparseSound.empty_el _)).
  - assert (pos : rank (vlevel_imax_nat i (S j)) = U 0 (vlevel_imax_nat i (S j)))
      by (destruct i; reflexivity).
    rewrite pos. exact (@u_pi 0 i (S j) A B (as_sparse a) b).
Qed.

Theorem hierarchy : Graph.Hierarchy sorts.
Proof.
  constructor.
  - intro u. unfold sorts. cbn [vlevel_eval]. destruct (vlevel_eval [] u).
    + apply SparseSound.empty_el.
    + apply u_sort.
  - intros u v eq. unfold sorts. rewrite eq. apply eqv_refl.
  - intros u v A B a b. exact (rank_product a b).
  - intros A x y a b c. exact (u_thin (Nat.le_refl 0) (as_sparse a) b c).
Qed.

(** With the family and constructor both interpreted by the empty
    graph, the minor premise and the function being defined have
    equivalent types. The recursor simply returns its minor premise. *)
Definition mot S := pi empty (fun _ => S).
Definition premise m := pi empty (fun p => app m (app empty p)).
Definition output m := pi empty (fun t => app m t).
Definition operator S := lam (mot S) (fun m => lam (premise m) (fun f => f)).
Local Abbreviation zero_env := (fun _ : nat => empty).
Local Abbreviation cont := (@MarkedEval.denote_cont sorts).

Lemma major_eq p : El empty p -> eqv (app empty p) p.
Proof.
  intros h. eapply eqv_trans; [|exact (empty_only h)].
  intro t. split; [intros [F [_ w]]; contradiction|contradiction].
Qed.

Lemma same_type m : eqv (premise m) (output m).
Proof.
  unfold premise, output. apply pi_congr; [apply eqv_refl| |].
  - intros p hp. exact (app_congr (eqv_refl m) (major_eq hp)).
  - exact (cont (push zero_env m) (VApp (VBVar 1) (VBVar 0))).
Qed.

Lemma operator_el S T : (forall m, eqv (premise m) (T m)) ->
  El (pi (mot S) (fun m => pi (premise m) (fun _ => T m))) (operator S).
Proof.
  intro eq. apply lam_el; [exact (cont zero_env (VLam minor (VBVar 0)))|].
  intros m hm. apply lam_el; [exact (cont zero_env (VBVar 0))|].
  intros f hf. exact (El_congr (eq m) (eqv_refl f) hf).
Qed.

Lemma operator_app S m f : El (mot S) m -> El (premise m) f ->
  eqv (app (app (operator S) m) f) f.
Proof.
  intros hm hf.
  eapply eqv_trans.
  - exact (app_congr (beta (cont zero_env (VLam minor (VBVar 0))) hm) (eqv_refl f)).
  - exact (beta (cont zero_env (VBVar 0)) hf).
Qed.

Lemma signature_case E W v a ci :
  venv_add_induct venv_empty (decl W v) = Some E ->
  venv_constants E a = Some ci ->
  (a = F /\ ci = Build_VConstant W (recTy v)) \/
  (a = maker /\ ci = cSig) \/ (a = owner /\ ci = bSig).
Proof.
  intro add. cbn in add. inversion add; subst E.
  cbn [venv_add_defeq venv_constants].
  destruct (name_eqb a F) eqn:e.
  - injection 1 as <-. left. exact (conj (name_eqb_eq _ _ e) eq_refl).
  - destruct (name_eqb a maker) eqn:k.
    + injection 1 as <-. right. left. exact (conj (name_eqb_eq _ _ k) eq_refl).
    + destruct (name_eqb a owner) eqn:b; [|discriminate].
      injection 1 as <-. right. right. exact (conj (name_eqb_eq _ _ b) eq_refl).
Qed.

Definition meaning v a us :=
  if name_eqb a F then operator (sorts (vlevel_inst us v)) else empty.

Lemma args_eq us vs : Forall2 vlevel_equiv us vs ->
  map (vlevel_eval []) us = map (vlevel_eval []) vs.
Proof. induction 1; [reflexivity|]. cbn. now rewrite H, IHForall2. Qed.

Theorem signature_valid E W v :
  venv_add_induct venv_empty (decl W v) = Some E ->
  ConstantGraph.signature sorts (meaning v) E.
Proof.
  intros add J a ci us vs k _ _ _ levels s.
  destruct (signature_case add k) as [[-> ->]|[[-> ->]|[-> ->]]].
  - split.
    + unfold meaning, sorts. rewrite !vlevel_inst_eval, (args_eq levels). apply eqv_refl.
    + exact (operator_el (sorts (vlevel_inst us v)) same_type).
  - split; [apply eqv_refl|apply SparseSound.empty_el].
  - split; [apply eqv_refl|apply SparseSound.empty_el].
Qed.

Definition abstract S k :=
  lam (mot S) (fun m => lam (premise m) (fun f => lam empty (k m f))).

Lemma abstract_eq S k :
  (forall m f p, El (mot S) m -> El (premise m) f -> El empty p ->
    eqv (k m f p) (app f p)) ->
  eqv (abstract S k) (operator S).
Proof.
  intro h. apply lam_congr; [apply eqv_refl| |exact (cont zero_env (VLam minor (VBVar 0)))].
  intros m hm. apply lam_congr; [apply eqv_refl| |exact (cont zero_env (VBVar 0))].
  intros f hf. eapply eqv_trans.
  - exact (@lam_congr empty empty (k m f) (fun p => app f p) (eqv_refl _)
      (fun p hp => h m f p hm hf hp) (cont (push zero_env f) (VApp (VBVar 1) (VBVar 0)))).
  - exact (eta (cont (push zero_env m) (fiber 1)) hf).
Qed.

Lemma rule_valid W v ks G :
  length ks = W -> ConstantGraph.Valid sorts (meaning v) G
    (vinstL ks (vdf_lhs (rule W v))) (vinstL ks (vdf_rhs (rule W v)))
    (vinstL ks (vdf_type (rule W v))).
Proof.
  intros len s g.
  cbn [rule vdf_lhs bind call vinstL]. rewrite (map_vlevel_inst_params len).
  set (S := sorts (vlevel_inst ks v)).
  assert (lhs : eqv (abstract S
      (fun m f p => app (app (app (operator S) m) f) (app empty p))) (operator S)).
  { apply abstract_eq. intros m f p hm hf hp.
    exact (app_congr (operator_app hm hf) (major_eq hp)). }
  assert (rhs : eqv (abstract S (fun _ f p => app f p)) (operator S)).
  { apply abstract_eq. intros; apply eqv_refl. }
  split; [exact (eqv_trans lhs (eqv_sym rhs))|].
  exact (El_congr (eqv_refl _) (eqv_sym lhs) (@operator_el S premise (fun _ => eqv_refl _))).
Qed.

Theorem rules_valid E W v :
  venv_add_induct venv_empty (decl W v) = Some E ->
  ConstantGraph.rules sorts (meaning v) E.
Proof.
  intro add. cbn in add. inversion add; subst E.
  intros J G d ks [->|[]] _ len. exact (@rule_valid W v ks G len).
Qed.

Theorem no_one E W v :
  venv_add_induct venv_empty (decl W v) = Some E -> ~ at_number E 1.
Proof.
  intros add sel. pose proof (ConstantGraph.closed_eq hierarchy (signature_valid add)
    (rules_valid add) sel) as eq.
  assert (a : D (U 0 1) (ty atom)).
  { right. split; [lia|constructor; constructor]. }
  exact (proj2 (excludes (U 0 1)) (proj1 (eq tau) (proj1 (observes a)))).
Qed.

Print Assumptions empty_only.
Print Assumptions as_sparse.
Print Assumptions rank_product.
Print Assumptions hierarchy.
Print Assumptions major_eq.
Print Assumptions same_type.
Print Assumptions operator_el.
Print Assumptions operator_app.
Print Assumptions signature_case.
Print Assumptions args_eq.
Print Assumptions signature_valid.
Print Assumptions abstract_eq.
Print Assumptions rule_valid.
Print Assumptions rules_valid.
Print Assumptions no_one.
