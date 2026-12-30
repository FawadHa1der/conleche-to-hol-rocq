(** A graph interpretation of a one-field family in Sort 1.
    Constructor results carry an atom. A neutral argument need not.
    The eliminator tests for the atom before exposing the minor result.
    This test is monotone and commutes with directed unions. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax SemanticModel.
From Joint Require Import SparseGraph SparseUniverse SparseEval MarkedEval.
From Joint Require HiddenGraph ConstantGraph SparseSound.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation empty := HiddenGraph.empty.
Local Abbreviation zero_env := (fun _ : nat => empty).
Definition B := U 0 0.
Definition mk := lam empty (fun _ => D B).
Definition mot S := pi B (fun _ => S).
Definition premise m := pi empty (fun p => app m (app mk p)).
Definition output m := pi B (fun t => app m t).
Definition observe f (x:Val) : Val := fun t => x atom /\ app f empty t.
Definition branch f := lam B (observe f).
Definition operator S := lam (mot S) (fun m => lam (premise m) branch).
Definition abstract S k :=
  lam (mot S) (fun m => lam (premise m) (fun f => lam empty (k m f))).
Definition rhs S := lam (mot S) (fun m => lam (premise m) (fun f => f)).

Lemma mk_el : El (pi empty (fun _ => B)) mk.
Proof.
  apply lam_el; [exact (@regular_cont _ zero_env (regular_fixed (D B)))|].
  intros _ _. split; [apply sub_refl|intros s t _ h _; exact h].
Qed.

Lemma marked p : app mk p atom.
Proof.
  exists []. split; [intros t h; contradiction|].
  split; [intros t h; contradiction|]. left. now split.
Qed.

Lemma mark_unique x : El B x -> x atom -> eqv (app mk empty) x.
Proof.
  intros h a.
  assert (full : forall y, El B y -> y atom -> eqv y (D B)).
  { intros y [le _] yes t. split; [apply le|].
    intros [[_ ->]|[bad _]]; [exact yes|inversion bad]. }
  exact (eqv_trans (full _ (app_el (@regular_cont _ zero_env (regular_fixed B))
    mk_el (SparseSound.empty_el _)) (marked empty)) (eqv_sym (full x h a))).
Qed.

Lemma observe_regular : regular (fun s => observe (s 1) (s 0)).
Proof.
  constructor.
  - intros s u su t [a v]. split; [exact (su 0 _ a)|].
    exact (app_mono (su 1) (sub_refl empty) v).
  - intros J p s H T t. split.
    + intros [a [F [fe v]]].
      destruct (proj1 (T 0 atom) a) as [i [ai m]].
      destruct (proj1 (T 1 (arr F t)) v) as [j [aj n]].
      destruct (@join J i j ai aj) as [k [ak [ik jk]]].
      exists k. split; [exact ak|]. split; [exact (H 0 i k ai ak ik _ m)|].
      exists F. exact (conj fe (H 1 j k aj ak jk _ n)).
    + intros [i [ai [a [F [fe v]]]]]. split.
      * apply (proj2 (T 0 atom)). now exists i.
      * exists F. split; [exact fe|]. apply (proj2 (T 1 (arr F t))). now exists i.
Qed.

Lemma observe_cont f : continuous (observe f).
Proof. exact (@regular_cont _ (push zero_env f) observe_regular). Qed.

Lemma branch_regular : regular (fun s => branch (s 0)).
Proof. exact (regular_bind (@lam_mono) (@lam_sup) (regular_fixed B) observe_regular). Qed.

Lemma branch_cont : continuous branch.
Proof. exact (@regular_cont _ zero_env branch_regular). Qed.

Lemma premise_regular : regular (fun s => premise (s 0)).
Proof.
  exact (@ConstantGraph.denote_regular (fun _ => empty) (fun _ _ => mk)
    (VForallE (VSort VLZero) (VApp (VBVar 1) (VApp (VConst NameAnon []) (VBVar 0))))).
Qed.

Lemma operator_cont : continuous (fun m => lam (premise m) branch).
Proof.
  exact (@regular_cont _ zero_env
    (regular_bind (@lam_mono) (@lam_sup) premise_regular branch_regular)).
Qed.

Lemma fibre_cont m : continuous (fun p => app m (app mk p)).
Proof.
  exact (@ConstantGraph.denote_cont (fun _ => empty) (fun _ _ => mk)
    (push zero_env m) (VApp (VBVar 1) (VApp (VConst NameAnon []) (VBVar 0)))).
Qed.

Lemma branch_el m f : El (premise m) f -> El (output m) (branch f).
Proof.
  intro hf. apply lam_el; [apply observe_cont|].
  intros x hx.
  assert (known : x atom -> El (app m x) (app f empty)).
  { intro a. exact (El_congr (app_congr (eqv_refl m) (mark_unique hx a))
       (eqv_refl _) (app_el (fibre_cont m) hf (SparseSound.empty_el _))). }
  split.
  - intros t [a h]. exact (proj1 (known a) _ h).
  - intros s t [a h] d st. exact (conj a (proj2 (known a) _ _ h d st)).
Qed.

Theorem operator_el S :
  El (pi (mot S) (fun m => pi (premise m) (fun _ => output m))) (operator S).
Proof.
  apply lam_el; [apply operator_cont|].
  intros m _. apply lam_el; [apply branch_cont|]. exact (@branch_el m).
Qed.

Theorem iota S m f p : El (mot S) m -> El (premise m) f -> El empty p ->
  eqv (app (app (app (operator S) m) f) (app mk p)) (app f p).
Proof.
  intros hm hf hp.
  pose proof (eqv_trans (app_congr (beta operator_cont hm) (eqv_refl f))
    (beta branch_cont hf)) as step.
  eapply eqv_trans; [exact (app_congr step (eqv_refl (app mk p)))|].
  pose proof (app_el (@regular_cont _ zero_env (regular_fixed B)) mk_el hp) as x.
  eapply eqv_trans; [exact (beta (observe_cont f) x)|].
  eapply eqv_trans; [|exact (app_congr (eqv_refl f) (HiddenGraph.empty_only hp))].
  intro t. split; [intros [_ h]; exact h|exact (conj (marked p))].
Qed.

(** Even untyped motives and minors yield no tokens at the empty input. *)
Theorem operator_empty S m f :
  eqv (app (app (app (operator S) m) f) empty) empty.
Proof.
  intro t. split; [|contradiction].
  intros [F [fe [G [_ [H [_ [_ [_ [_ [[_ [a [ha _]]] _]]]]]]]]]].
  exact (fe a ha).
Qed.

Lemma identity_regular : regular (fun s => s 0).
Proof. split; [intros s t H; apply H|intros J p s H T; apply T]. Qed.

Lemma rhs_cont : continuous (fun m => lam (premise m) (fun f => f)).
Proof.
  exact (@regular_cont _ zero_env
    (regular_bind (@lam_mono) (@lam_sup) premise_regular identity_regular)).
Qed.

Theorem abstract_el S :
  El (pi (mot S) (fun m => pi (premise m) (fun _ => premise m))) (rhs S).
Proof.
  apply lam_el; [apply rhs_cont|].
  intros m _. apply lam_el; [exact (@regular_cont _ zero_env identity_regular)|auto].
Qed.

Theorem abstract_eq S k :
  (forall m f p, El (mot S) m -> El (premise m) f -> El empty p ->
    eqv (k m f p) (app f p)) -> eqv (abstract S k) (rhs S).
Proof.
  intro h. apply lam_congr; [apply eqv_refl| |apply rhs_cont].
  intros m hm. apply lam_congr; [apply eqv_refl| |exact (@regular_cont _ zero_env identity_regular)].
  intros f hf. eapply eqv_trans.
  - exact (@lam_congr empty empty (k m f) (fun p => app f p)
      (eqv_refl _) (fun p hp => h m f p hm hf hp)
      (@MarkedEval.denote_cont (fun _ => empty) (push zero_env f) (VApp (VBVar 1) (VBVar 0)))).
  - exact (eta (fibre_cont m) hf).
Qed.
Print Assumptions mk_el.
Print Assumptions marked.
Print Assumptions mark_unique.
Print Assumptions observe_regular.
Print Assumptions observe_cont.
Print Assumptions branch_regular.
Print Assumptions branch_cont.
Print Assumptions premise_regular.
Print Assumptions operator_cont.
Print Assumptions fibre_cont.
Print Assumptions branch_el.
Print Assumptions operator_el.
Print Assumptions iota.
Print Assumptions operator_empty.
Print Assumptions identity_regular.
Print Assumptions rhs_cont.
Print Assumptions abstract_el.
Print Assumptions abstract_eq.
