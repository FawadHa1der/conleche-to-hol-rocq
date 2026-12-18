(** Direct specializations of the four DefEqInjectivity fields. The
    second and fourth are restricted only at their endpoints, using
    the formation judgment nWF. The first and third are unrestricted
    and reused from EquationsFields. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence.
From ConLeche Require Import SetTheory.
From Joint Require Import Nest NestKernel NestReflect StratReduction EquationsFields.
Import ListNotations.
Unset Implicit Arguments.

Lemma level_ok U G t u : nWF U G t u -> vlevel_wf U u.
Proof. induction 1; [assumption|assumption|now split]. Qed.

Definition same_sorts (G H : list VExpr) :=
  forall i u v, nth_error G i = Some (VSort u) ->
                  nth_error H i = Some (VSort v) -> vlevel_equiv u v.

Lemma same_self G : same_sorts G G.
Proof.
  intros i u v h k. assert (u = v) by congruence.
  subst v. apply vlevel_equiv_refl.
Qed.

Lemma same_cons G H a b :
  same_sorts G H -> Match a b -> same_sorts (raw a :: G) (raw b :: H).
Proof.
  intros he hm [|i] u v h k; [|exact (he _ _ _ h k)].
  destruct a, b; cbn [nth_error raw] in h, k; inversion h; inversion k; subst. exact hm.
Qed.

Lemma match_levels U G H t s u v :
  nWF U G t u -> nWF U H s v -> same_sorts G H -> Match t s -> vlevel_equiv u v.
Proof.
  intros wt. revert H s v.
  induction wt as [G l wl|G i l wl lk|G a b u v wa ia wb ib];
    intros H s w ws he hm; inversion ws; subst; cbn [Match] in hm; try contradiction.
  - now apply vlevel_succ_congr.
  - subst. eapply he; eapply lookup_sort; [exact lk|reflexivity|eassumption|reflexivity].
  - destruct hm as [ha hb]. apply vlevel_imax_congr.
    + eapply ia; eassumption.
    + eapply ib; [eassumption|now apply same_cons|exact hb].
Qed.

(** Rebuild the canonical level *within* the supplied depth. Inverting
    the core leaves enough room to reconstruct each subderivation.
    No unrestricted uniqueness of typing is invoked. *)
Lemma strat_canonical E U G t u :
  nWF U G t u -> forall T n,
  VHasTypeStratified E U G (raw t) T true n ->
  VHasTypeStratified E U G (raw t) (VSort u) true n.
Proof.
  induction 1 as [G l wl|G i l wl lk|G a b u v wa ia wb ib];
    intros T n ht.
  - apply VHTSt_base, VHTSt_sort'; [exact wl|exact wl|apply vlevel_equiv_refl].
  - destruct (VHasTypeStratified_to_core ht) as [R core].
    inversion core; subst. apply VHTSt_base.
    eapply VHTSt_bvar with (u := VLSucc l); [exact lk|].
    apply VHTSt_base, VHTSt_sort'; [exact wl|exact wl|apply vlevel_equiv_refl].
  - destruct (strat_pi_depth ht) as [x [y [k [-> [ha hb]]]]].
    apply VHTSt_base, VHTSt_forallE.
    + exact (level_ok _ _ _ _ wa).
    + exact (level_ok _ _ _ _ wb).
    + exact (ia _ _ ha).
    + exact (ib _ _ hb).
Qed.

Fixpoint shift (n k : nat) (t : Form) :=
  match t with
  | NSort u => NSort u
  | NVar i => NVar (vliftVar n i k)
  | NPi a b => NPi (shift n k a) (shift n (S k) b)
  end.

Lemma shift_raw t n k : raw (shift n k t) = vliftN n k (raw t).
Proof.
  revert k. induction t; intro k; [reflexivity|reflexivity|].
  cbn [raw shift vliftN]. now rewrite IHt1, IHt2.
Qed.

Lemma shift_wf U G t u n :
  nWF U G t u -> forall k H, VCtxLiftN n k G H -> nWF U H (shift n k t) u.
Proof.
  induction 1 as [G l wl|G i l wl lk|G a b u v wa ia wb ib];
    intros k H lift.
  - now apply wf_sort.
  - apply wf_var; [exact wl|]. exact (VCtxLiftN_lookup lift lk).
  - apply wf_pi; [exact (ia _ _ lift)|]. rewrite shift_raw. apply ib. now constructor.
Qed.

Lemma shift_match t s n k :
  Match (shift n k t) (shift n k s) <-> Match t s.
Proof.
  revert s k. induction t as [u|i|a ia b ib]; intros [v|j|c d] k;
    cbn [shift Match]; try tauto.
  - unfold vliftVar. destruct (Nat.ltb_spec i k), (Nat.ltb_spec j k); lia.
  - now rewrite ia, ib.
Qed.

Section Fields.
Context {V : Type} `{ST : SetTheory V}.

Theorem nest_forallE_inv_stratified U G a b c d u v w z T T' n n' :
  nWF U G a u -> nWF U (raw a :: G) b v ->
  nWF U G c w -> nWF U (raw c :: G) d z ->
  VCtxWF venv_empty U G ->
  VIsDefEqU venv_empty U G (VForallE (raw a) (raw b)) (VForallE (raw c) (raw d)) ->
  VHasTypeStratified venv_empty U G (VForallE (raw a) (raw b)) T true n ->
  VHasTypeStratified venv_empty U G (VForallE (raw c) (raw d)) T' true n' ->
  (exists x, VIsDefEq venv_empty U G (raw a) (raw c) (VSort x) /\
     VHasTypeStratified venv_empty U G (raw a) (VSort x) true n) /\
  (exists y, VIsDefEq venv_empty U (raw a :: G) (raw b) (raw d) (VSort y) /\
     VHasTypeStratified venv_empty U (raw a :: G) (raw b) (VSort y) true n /\
     VHasTypeStratified venv_empty U (raw c :: G) (raw d) (VSort y) true n').
Proof.
  intros wa wb wc wd hg eq ht ht'.
  destruct (@lean_reflect V ST _ _ _ _ _ _ hg
      (wf_pi _ _ _ _ _ _ wa wb) (wf_pi _ _ _ _ _ _ wc wd) eq) as [ha hb].
  destruct (strat_pi_depth ht) as [m [p [k [-> [xa xb]]]]].
  destruct (strat_pi_depth ht') as [q [r [j [-> [xc xd]]]]].
  split.
  - exists u. split; [exact (match_typed _ _ _ _ _ _ _ wa wc ha)|].
    apply (VHasTypeStratified_mono (Nat.le_succ_diag_r _)).
    exact (strat_canonical _ _ _ _ _ wa _ _ xa).
  - exists v. split; [exact (match_across _ _ _ _ _ _ _ _ wb wd hb)|]. split.
    + apply (VHasTypeStratified_mono (Nat.le_succ_diag_r _)).
      exact (strat_canonical _ _ _ _ _ wb _ _ xb).
    + pose proof (match_levels _ _ _ _ _ _ _ wb wd
                   (same_cons _ _ _ _ (same_self G) ha) hb) as he.
      exact (strat_change_level (level_ok _ _ _ _ wd) (level_ok _ _ _ _ wb)
              (vlevel_equiv_symm he) (strat_canonical _ _ _ _ _ wd _ _ xd)).
Qed.

Theorem nest_weakN_iff U n k G G' t s u v :
  nWF U G t u -> nWF U G s v ->
  VCtxWF venv_empty U G' -> VCtxLiftN n k G G' ->
  (VIsDefEqU venv_empty U G' (vliftN n k (raw t)) (vliftN n k (raw s)) <->
   VIsDefEqU venv_empty U G (raw t) (raw s)).
Proof.
  intros ht hs hg lift. split.
  - rewrite <- !shift_raw. intro h. exists (VSort u).
    apply (match_typed _ _ _ _ _ _ _ ht hs).
    apply (proj1 (shift_match t s n k)).
    exact (@lean_reflect V ST _ _ _ _ _ _ hg (shift_wf _ _ _ _ _ ht _ _ lift)
             (shift_wf _ _ _ _ _ hs _ _ lift) h).
  - intros [A h]. exists (vliftN n k A).
    exact (VIsDefEq_weakN (VEnvWF_closed VEnvWF_empty) h lift).
Qed.

End Fields.

Print Assumptions strat_canonical.
Print Assumptions nest_forallE_inv_stratified.
Print Assumptions nest_weakN_iff.
