(** Coherence of finite-normalization candidates under sorted conversion. *)
From Joint Require Export EquationsNorm.
From Joint Require Import StratEndpoints.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma cand_pair {R T L} : CandEq R L -> CandEq T L -> CandEq R T.
Proof. intros H K x; rewrite (H x), (K x); reflexivity. Qed.

Lemma shift_sorted {U G A C} D :
  SortedEq venv_empty U G A C ->
  SortedEq venv_empty U (D ++ G) (Shift D A) (Shift D C).
Proof.
  intros [u H]. exists u.
  exact (VIsDefEq_weakN (VEnvWF_closed VEnvWF_empty) H
    (VCtxLiftN_zero D G eq_refl)).
Qed.

Lemma karg_pair {U G R T} :
  (forall D, wf U (D ++ G) -> CandEq (R D) (T D)) ->
  forall x, KArg U G R x <-> KArg U G T x.
Proof.
  intros K x; split; intros F D W; apply (K _ W); exact (F D W).
Qed.

Lemma arr_pair {U G A C R T F L} :
  SortedEq venv_empty U G A C ->
  (forall x, KArg U G R x <-> KArg U G T x) ->
  (forall x, has U G x A -> KArg U G R x -> CandEq (F x) (L x)) ->
  CandEq (Arr U G A R F) (Arr U G C T L).
Proof.
  intros [u D] X M f; split; intros [H K]; split; try exact H.
  - intros x Cx Tx.
    pose proof (VDF_defeqDF (VDF_symm D) Cx) as Ax.
    pose proof (proj2 (X x) Tx) as Rx. apply (M _ Ax Rx); exact (K _ Ax Rx).
  - intros x Ax Rx. apply (M _ Ax Rx). exact (K _ (VDF_defeqDF D Ax) (proj1 (X x) Rx)).
Qed.

Theorem dec_unique {U G A A' i R T} :
  SortedPiCancellation venv_empty -> wf U G ->
  SortedEq venv_empty U G A A' ->
  Dec U G A i R -> Dec U G A' i T -> CandEq R T.
Proof.
  intros pi wg E H. revert A' T E wg.
  induction H as [G A e k R red ne f P|G A u R red f P|
    G A A0 B R red f P|G A A0 B i j R F V red f ta tb dom IHd cod IHc P];
    intros A' T E wg H'; inversion H'; subst;
    match goal with
    | Y : steps _ _ A' _ |- _ => pose proof (strat_head_eq pi wg E red Y) as eq
    end.
  all: try solve [eapply cand_pair; eassumption].
  all: try solve [exfalso; eapply strat_neutral_disjoint_sort;
    [exact wg|eassumption|first [exact eq|apply sorted_sym; exact eq]]].
  all: try solve [exfalso; eapply strat_neutral_disjoint_pi;
    [exact wg|eassumption|first [exact eq|apply sorted_sym; exact eq]]].
  all: try solve [exfalso; eapply strat_empty_apart;
    [exact wg|first [exact eq|apply sorted_sym; exact eq]]].
  all: try lia.
  - rewrite H in H4. exact (cand_pair P H4).
  - destruct (pi _ _ _ _ _ _ wg eq) as [da db].
    destruct ta as [u [ha <-]]. destruct H2 as [u' [ha' <-]].
    destruct tb as [v [hb hv]]. destruct H3 as [v' [hb' hv']].
    pose proof (VEnvWF_closed VEnvWF_empty) as cl.
    pose proof da as [p a]. pose proof db as [q b].
    assert (du : height U u' = height U u).
    { transitivity (height U p).
      - exact (strat_empty_sort_unique wg ha' (VIsDefEq_refl_r a) _).
      - exact (strat_empty_sort_unique wg (VIsDefEq_refl_l a) ha _). }
    rewrite du in H4.
    assert (dv : S j0 = S j).
    { rewrite <- hv, <- hv'. transitivity (height U q).
      - exact (strat_empty_sort_unique (strat_cons wg ha')
          hb' (VIsDefEq_refl_r (VIsDefEq_defeqDF_l cl a b)) _).
      - exact (strat_empty_sort_unique (strat_cons wg ha) (VIsDefEq_refl_l b) hb _). }
    rewrite dv in H5.
    assert (args : forall x, KArg U G R x <-> KArg U G R0 x).
    { apply karg_pair. intros D wd. exact (IHd _ wd _ _ (shift_sorted D da) wd (H4 _ wd)). }
    assert (arr : CandEq (Arr U G A0 R F) (Arr U G A1 R0 F0)).
    { apply arr_pair; [exact da|exact args|].
      intros x hx kx. eapply IHc; [exact hx|exact kx| |exact wg|].
      - exists q. exact (VIsDefEq_inst0 cl b hx).
      - exact (H5 _ (VDF_defeqDF a hx) (proj1 (args x) kx)). }
    intros x. rewrite (P x), (H8 x). exact (arr x).
Qed.

Print Assumptions dec_unique.
