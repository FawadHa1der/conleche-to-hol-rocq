(** Direct reflection through the typed PER, without a set model.
    The result transports to any declaration trace admitting Pull.
    Only the endpoints are restricted. The trace may use declarations
    and terms well beyond the endpoint grammar. *)
From Stdlib Require Import List Arith.PeanoNat.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  InjectivityPreservation EnvDeclTheory.
From Joint Require Import Nest NestKernel NestInversion NestSpine NestNeutral
  Pullback PullTrace SepCancel StratEndpoints StratChain.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma variable_apart U G i s u :
  VCtxWF venv_empty U G -> VLookup G i (VSort u) ->
  VIsDefEqU venv_empty U G (VBVar i) (raw s) -> NVar i = s.
Proof.
  intros wg lk [T e].
  pose proof (@VDF_bvar venv_empty U G i _ lk) as h.
  pose proof (strat_retype VEnvWF_empty strat_empty_sorts empty_sorted_pi wg h e) as k.
  destruct (empty_neutral_disjoint wg (neu_var i) (ex_intro _ _ k)) as [noSort noPi].
  destruct s as [l|j|a b].
  - exfalso. exact (noSort l eq_refl).
  - assert (hu : VHasType venv_empty U G (VSort u) (VSort (VLSucc u))).
    { apply VHasType_sort. exact (VIsDefEq_sort_r VEnvWF_empty wg h). }
    pose proof (@base_spine_inversion U G (VBVar i) (VBVar j) (VSort u)
      (VLSucc u) wg h hu ltac:(intros f; specialize (f []); discriminate)
      (ex_intro _ _ k) (neu_var i) (neu_var j) (or_introl (ex_intro _ u eq_refl))) as sp.
    inversion sp; reflexivity.
  - exfalso. exact (noPi _ _ eq_refl).
Qed.

(** Deliberately allow the second endpoint to be formed in a different
    context. The left domain is used after a dependent Π cancellation.
    No auxiliary equation between contexts is needed. *)
Lemma reflect_across U G H t s u v :
  nWF U G t u -> nWF U H s v ->
  VCtxWF venv_empty U G ->
  VIsDefEqU venv_empty U G (raw t) (raw s) -> Match t s.
Proof.
  intros ht. revert H s v.
  induction ht as [G l wl|G i u wu lk|G a b u v wa ia wb ib];
    intros H s w hs wg h.
  - inversion hs; subst.
    + exact (empty_sort_inv wg h).
    + exfalso.
      destruct h as [T eq]. pose proof (@VHasType_sort venv_empty U G l wl) as hl.
      pose proof (strat_retype VEnvWF_empty strat_empty_sorts empty_sorted_pi wg hl eq) as k.
      exact (proj1 (empty_neutral_disjoint wg (neu_var _)
                    (ex_intro _ _ (VDF_symm k))) l eq_refl).
    + exfalso. exact (empty_sort_forallE_inv wg h).
  - rewrite <- (variable_apart wg lk h). reflexivity.
  - pose proof (raw_typed venv_empty _ _ _ _ (wf_pi _ _ _ _ _ _ wa wb)) as tp.
    destruct h as [T eq].
    pose proof (strat_retype VEnvWF_empty strat_empty_sorts empty_sorted_pi wg tp eq) as k.
    inversion hs as [H0 l wl|H0 j z wz lj|H0 c d m n wc wd]; subst.
    + exfalso. exact (empty_sort_forallE_inv wg (ex_intro _ _ (VDF_symm k))).
    + exfalso. exact (proj2 (empty_neutral_disjoint wg (neu_var j)
                    (ex_intro _ _ (VDF_symm k))) _ _ eq_refl).
    + destruct (@empty_sorted_pi U G (raw a) (raw b) (raw c) (raw d) wg
                  (ex_intro _ _ k)) as [[x hx] [y hy]].
      split.
      * exact (ia H _ _ wc wg (ex_intro _ _ hx)).
      * exact (ib _ _ _ wd (strat_cons wg (raw_typed _ _ _ _ _ wa))
                (ex_intro _ _ hy)).
Qed.

Lemma constant_raw f : ConstantMap f -> forall t d, f d (raw t) = raw t.
Proof.
  intros cf t. induction t as [u|i|a ia b ib]; intros d.
  - apply (cm_sort cf).
  - apply (cm_bvar cf).
  - cbn [raw]. now rewrite (cm_pi cf), ia, ib.
Qed.

Lemma nth_sort_lookup G i u :
  nth_error G i = Some (VSort u) -> VLookup G i (VSort u).
Proof.
  revert i. induction G as [|a G ih]; intros [|i] h; try discriminate.
  - cbn [nth_error] in h. injection h as h. subst. exact (VLookupZero _ _).
  - exact (@VLookupSucc _ _ _ _ (ih i h)).
Qed.

Lemma constant_sort G f K i u :
  ConstantMap f -> nth_error G i = Some (VSort u) ->
  nth_error (cm_ctx f G ++ K) i = Some (VSort u).
Proof.
  intro cf. revert i. induction G as [|a G ih]; intros [|i] h; try discriminate.
  - cbn [nth_error] in h. injection h as h. subst.
    cbn [cm_ctx app nth_error]. now rewrite (cm_sort cf).
  - exact (ih i h).
Qed.

Lemma constant_form U G t u f K :
  nWF U G t u -> ConstantMap f -> nWF U (cm_ctx f G ++ K) t u.
Proof.
  intros wt cf. induction wt as [G l wl|G i u wu lk|G a b u v wa ia wb ib].
  - now apply wf_sort.
  - apply wf_var; [exact wu|]. apply nth_sort_lookup.
    exact (@constant_sort G f K i u cf (lookup_sort _ _ _ lk _ eq_refl)).
  - apply wf_pi; [exact ia|]. cbn [cm_ctx app] in ib.
    now rewrite (constant_raw cf) in ib.
Qed.

Theorem pull_exact E U G t s u v :
  Pull E venv_empty -> VCtxWF E U G -> nWF U G t u -> nWF U G s v ->
  (VIsDefEqU E U G (raw t) (raw s) <-> Match t s).
Proof.
  intros sim wg ht hs. split.
  - intros [T e]. destruct (sim _ _ _ _ _ wg e) as [f [K [cf [wk h]]]].
    rewrite !(constant_raw cf) in h.
    exact (reflect_across (constant_form K ht cf) hs wk (ex_intro _ _ h)).
  - intro h. exists (VSort u). exact (match_typed _ _ _ _ _ _ _ ht hs h).
Qed.

Theorem empty_exact U G t s u v :
  VCtxWF venv_empty U G -> nWF U G t u -> nWF U G s v ->
  (VIsDefEqU venv_empty U G (raw t) (raw s) <-> Match t s).
Proof. exact (@pull_exact _ U G t s u v (@pull_id venv_empty)). Qed.

Theorem pure_exact E U G t s u v :
  VEnvPureWF E -> VCtxWF E U G -> nWF U G t u -> nWF U G s v ->
  (VIsDefEqU E U G (raw t) (raw s) <-> Match t s).
Proof. intro p. exact (@pull_exact _ U G t s u v (pull_pure p)). Qed.

Theorem declaration_trace_exact ds E U G t s u v :
  VEnvDeclsWF ds E -> forallb no_fresh_equations ds = true ->
  VCtxWF E U G -> nWF U G t u -> nWF U G s v ->
  (VIsDefEqU E U G (raw t) (raw s) <-> Match t s).
Proof.
  intros tr ok. exact (@pull_exact _ U G t s u v (pull_trace (pull_checked_trace tr ok))).
Qed.

Print Assumptions variable_apart.
Print Assumptions pull_exact.
Print Assumptions empty_exact.
Print Assumptions pure_exact.
Print Assumptions declaration_trace_exact.
