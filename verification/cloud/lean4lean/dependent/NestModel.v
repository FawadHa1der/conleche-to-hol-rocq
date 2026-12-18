(** A second, independent variable for every binder. In the observational
    semantics the product over the transformed domain retains its value.
    A product over Prop then tests the body at the two truth values, even
    when there was no element in the original domain. No valuation of
    the original term is assumed to extend across an empty domain. *)
From Stdlib Require Import List Arith PeanoNat Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping.
From ConLeche Require Import SetTheory Syntax Denotes Semantics.
From Joint Require Import UniverseBridge ProductBoundary Continuation
  Propagation ConObserve TaggedTree TaggedKernel Nest.
Import ListNotations.
Unset Implicit Arguments.

Section Model.
Context {V : Type} `{ST : SetTheory V}.

Fixpoint den (ls : list nat) (rho : nat -> V) (t : Form) : V :=
  match t with
  | NSort u => wrap unitSet (typeU (vlevel_eval ls u))
  | NVar i => wrap unitSet (rho i)
  | NPi a b =>
      wrap (den ls rho a)
           (observeSpace (typeU 0) (fun x => den ls (push x rho) b))
  end.

Lemma den_live ls rho t :
  den ls rho t <> empty /\ den ls rho t <> unitSet.
Proof.
  induction t; apply wrap_live; [exact unitSet_ne_empty | exact unitSet_ne_empty |].
  exact (proj1 IHt1).
Qed.

Lemma atom_not_pi ls rho x a b :
  wrap unitSet x <> den ls rho (NPi a b).
Proof.
  intro h. cbn [den] in h.
  apply (proj2 (den_live ls rho a)). symmetry.
  exact (proj1 (wrap_components unitSet_ne_empty h)).
Qed.

Lemma sort_not_var ls rho u i :
  rho i ∈ˢ typeU 0 -> den ls rho (NSort u) <> den ls rho (NVar i).
Proof.
  intros hi h. cbn [den] in h.
  pose proof (proj2 (wrap_components unitSet_ne_empty h)) as he.
  rewrite <- he in hi. apply (ne_pt_of_mem_univ_zero (empty_mem_typeU 0)).
  exact (eq_pt_of_mem_univ_zero hi (empty_mem_typeU _)).
Qed.

Lemma den_pi ls rho sig a b c d :
  den ls rho (NPi a b) = den ls sig (NPi c d) <->
  den ls rho a = den ls sig c /\
  forall x, x ∈ˢ typeU 0 -> den ls (push x rho) b = den ls (push x sig) d.
Proof.
  cbn [den]. split.
  - intro h. destruct (wrap_components (proj1 (den_live ls rho a)) h) as [ha hb].
    apply observe_exact in hb. exact (conj ha (proj2 hb)).
  - intros [ha hb]. rewrite ha. f_equal. apply observe_exact. now split.
Qed.

Lemma den_ext ls t rho sig :
  (forall i, rho i = sig i) -> den ls rho t = den ls sig t.
Proof.
  revert rho sig. induction t as [u|i|a ia b ib]; intros rho sig he.
  - reflexivity.
  - cbn [den]. now rewrite he.
  - apply den_pi. split; [now apply ia |].
    intros x _. apply ib. intros [|i]; [reflexivity |apply he].
Qed.

Lemma match_den t s :
  Match t s -> forall ls rho, den ls rho t = den ls rho s.
Proof.
  revert s. induction t as [u|i|a ia b ib]; intros [v|j|c d] h ls rho;
    cbn [Match] in h; try contradiction.
  - cbn [den]. now rewrite (h ls).
  - now subst.
  - apply den_pi. split; [apply ia; exact (proj1 h)|].
    intros x _. apply ib. exact (proj2 h).
Qed.

(** A family of tests is enough if the columns for distinct variables
    differ somewhere. Nonemptiness is needed for closed subterms. *)
Record Separates (k : nat) (R : (nat -> V) -> Prop) : Prop := {
  test_exists : exists rho, R rho;
  test_valid : forall rho, R rho -> forall i, i < k -> rho i ∈ˢ typeU 0;
  test_injective : forall i j, i < k -> j < k ->
    (forall rho, R rho -> rho i = rho j) -> i = j
}.

Definition more (R : (nat -> V) -> Prop) (sig : nat -> V) :=
  exists rho x, R rho /\ x ∈ˢ typeU 0 /\ sig = push x rho.

Lemma separates_more k R : Separates k R -> Separates (S k) (more R).
Proof.
  intros [[rho hr] valid inj]. constructor.
  - exists (push empty rho), rho, empty. repeat split; try assumption.
    apply empty_mem_typeU.
  - intros sig [r [x [h [hx ->]]]] [|i] hi; [exact hx |].
    apply (valid r h). lia.
  - intros [|i] [|j] hi hj he.
    + reflexivity.
    + exfalso. apply unitSet_ne_empty. transitivity (rho j).
      * apply (he (push unitSet rho)). exists rho, unitSet. repeat split;
          [assumption|exact unitSet_mem_univ_zero].
      * symmetry. apply (he (push empty rho)). exists rho, empty. repeat split;
          [assumption|apply empty_mem_typeU].
    + exfalso. apply unitSet_ne_empty. transitivity (rho i).
      * symmetry. apply (he (push unitSet rho)). exists rho, unitSet. repeat split;
          [assumption|exact unitSet_mem_univ_zero].
      * apply (he (push empty rho)). exists rho, empty. repeat split;
          [assumption|apply empty_mem_typeU].
    + f_equal. apply inj; [lia|lia|]. intros r h.
      apply (he (push empty r)). exists r, empty. repeat split;
          [assumption|apply empty_mem_typeU].
Qed.

Theorem den_exact k R t s :
  Separates k R -> scope k t -> scope k s ->
  ((forall ls rho, R rho -> den ls rho t = den ls rho s) <-> Match t s).
Proof.
  intros sep wt ws. split; [|intros h ls rho _; now apply match_den].
  revert s k R sep wt ws.
  induction t as [u|i|a ia b ib]; intros [v|j|c d] k R hs ht hu he;
    cbn [scope] in ht, hu; cbn [Match];
    destruct (test_exists _ _ hs) as [r hr].
  - apply (proj1 (sort_reflection u v)). intro ls.
    specialize (he ls r hr). cbn [den] in he.
    exact (proj2 (wrap_components unitSet_ne_empty he)).
  - exact (sort_not_var [] r u j (test_valid _ _ hs r hr j hu) (he [] r hr)).
  - exact (atom_not_pi [] r _ c d (he [] r hr)).
  - exact (sort_not_var [] r v i (test_valid _ _ hs r hr i ht) (eq_sym (he [] r hr))).
  - apply (test_injective _ _ hs i j ht hu). intros rho h.
    specialize (he [] rho h). cbn [den] in he.
    exact (proj2 (wrap_components unitSet_ne_empty he)).
  - exact (atom_not_pi [] r _ c d (he [] r hr)).
  - exact (atom_not_pi [] r _ a b (eq_sym (he [] r hr))).
  - exact (atom_not_pi [] r _ a b (eq_sym (he [] r hr))).
  - split.
    + apply (ia c k R hs (proj1 ht) (proj1 hu)).
      intros ls rho h. exact (proj1 (proj1 (den_pi _ _ _ _ _ _ _) (he ls rho h))).
    + apply (ib d (S k) (more R) (separates_more _ _ hs) (proj2 ht) (proj2 hu)).
      intros ls sig [rho [x [h [hx ->]]]].
      exact (proj2 (proj1 (den_pi _ _ _ _ _ _ _) (he ls rho h)) x hx).
Qed.

Theorem den_to_lean L U G t s u v R :
  nWF U G t u -> nWF U G s v -> Separates (length G) R ->
  (forall ls rho, R rho -> den ls rho t = den ls rho s) ->
  VIsDefEq L U G (raw t) (raw s) (VSort u).
Proof.
  intros wt ws sep he. apply (match_typed L U G t s u v wt ws).
  exact (proj1 (den_exact _ _ _ _ sep (wf_scope _ _ _ _ wt)
                 (wf_scope _ _ _ _ ws)) he).
Qed.

Theorem seen_interp E cval t ls sig :
  interp cval E (UniverseBridge.env ls) sig (seen t) =
  den ls (fun i => sig (slot i)) t.
Proof.
  revert sig. induction t as [u|i|a ia b ib]; intro sig;
    cbn [seen den]; try unfold eMark; unfold wrap; rewrite eObserve_interp.
  - rewrite eTag_interp. apply observe_exact. split; [reflexivity|].
    intros x _. cbn [interp]. now rewrite con_eval.
  - rewrite eTag_interp. apply observe_exact. split; [reflexivity|].
    intros x _. reflexivity.
  - apply observe_exact. split; [apply ia |]. intros x _.
    rewrite eObserve_interp. apply observe_exact. split; [reflexivity|].
    intros y _. rewrite ib. apply den_ext. intros [|i]; reflexivity.
Qed.

Theorem vseen_reads t ls sig :
  Reads ls sig (vseen t) (den ls (fun i => sig (slot i)) t).
Proof.
  assert (hm : forall r, Reads ls r (predicates bottom_term) unitSet).
  { intro r. rewrite <- pred_empty. apply predicates_read. apply bottom_value. }
  revert sig. induction t as [u|i|a ia b ib]; intro sig;
    cbn [vseen den]; unfold wrap; apply observe_reads.
  - apply hm.
  - intro x. apply read_sort.
  - apply hm.
  - intro x. exact (read_var ls _ (S (slot i))).
  - apply ia.
  - intro x. apply observe_reads; [exact (read_sort ls _ VLZero)|].
    intro y.
    specialize (ib (push y (push x sig))).
    rewrite (den_ext ls b (fun i => push y (push x sig) (slot i)) (push y (fun i => sig (slot i)))
      ltac:(intros [|j]; reflexivity)) in ib.
    exact ib.
Qed.

End Model.

Print Assumptions den_pi.
Print Assumptions den_exact.
Print Assumptions den_to_lean.
Print Assumptions seen_interp.
Print Assumptions vseen_reads.
