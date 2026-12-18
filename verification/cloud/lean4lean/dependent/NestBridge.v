(** A semantics-preserving compilation of the dependent fragment. Unary
    normalization acts only on universes at sort leaves. It preserves
    the LeanPort judgment, keeps the original variables and binders, and
    makes ConLeche DefEq exact even when its unnormalized level comparison
    would have been inconclusive. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  InjectivityPreservation EnvDeclTheory.
From ConLeche Require Import Syntax LevelCompare Kernel.
From Joint Require Import UniverseBridge Nest NestKernel NestTransfer NestExact
  NestCanonical NestDecide Pullback PullTrace.
Import ListNotations UniverseCompare.
Set Implicit Arguments.
Unset Strict Implicit.

Theorem canonical_comparison u v :
  con_check (canonical u) (canonical v) = Some true <-> vlevel_equiv u v.
Proof.
  rewrite <- canonical_exact. split.
  - intro h.
    rewrite <- (canonical_idempotent u), <- (canonical_idempotent v).
    apply canonical_exact, comparison_sound. now left.
  - intro e. unfold con_check. rewrite e. apply isEquiv_refl.
Qed.

Fixpoint canon (t : Form) :=
  match t with
  | NSort u => NSort (canonical u)
  | NVar i => NVar i
  | NPi a b => NPi (canon a) (canon b)
  end.

Theorem canon_exact t s : canon t = canon s <-> Match t s.
Proof.
  revert s. induction t as [u|i|a ia b ib]; intros [v|j|c d]; cbn [canon Match].
  all: try solve [split; [discriminate|contradiction]].
  - rewrite <- canonical_exact. split; congruence.
  - split; congruence.
  - rewrite <- ia, <- ib. split; [intro h; injection h; now split | intros [-> ->]; reflexivity].
Qed.

Lemma canon_idempotent t : canon (canon t) = canon t.
Proof. induction t; cbn [canon]; [now rewrite canonical_idempotent|reflexivity|congruence]. Qed.

(** The context can change under a Π binder. A use of a type variable
    must still refer to a sort with the same denotation, but the literal
    universe syntax in the new declaration need not agree. *)
Definition preserves (U : nat) (G H : list VExpr) :=
  forall i u, nth_error G i = Some (VSort u) -> vlevel_wf U u ->
    exists v, nth_error H i = Some (VSort v) /\ vlevel_wf U v /\ vlevel_equiv u v.

Lemma canon_more U G H a :
  preserves U G H -> preserves U (raw a :: G) (raw (canon a) :: H).
Proof.
  intros p [|i] u hu wu; [|exact (p i u hu wu)].
  destruct a; cbn [raw nth_error] in hu; inversion hu; subst.
  exists (canonical u). split; [reflexivity|]. split; [now apply canonical_wf|].
  apply vlevel_equiv_symm, canonical_value.
Qed.

Lemma canon_preserves U G H t u :
  nWF U G t u -> preserves U G H ->
  exists v, nWF U H (canon t) v /\ vlevel_equiv u v.
Proof.
  intro wt. revert H. induction wt as [G l wl|G i l wl lk|G a b u v wa ia wb ib];
    intros H pr; cbn [canon].
  - exists (VLSucc (canonical l)). split.
    + apply wf_sort. now apply canonical_wf.
    + apply vlevel_succ_congr, vlevel_equiv_symm, canonical_value.
  - destruct (pr _ _ (lookup_sort _ _ _ lk _ eq_refl) wl) as [v [hv [wv e]]].
    exists v. split; [apply wf_var; [exact wv|now apply nth_sort_lookup]|exact e].
  - destruct (ia H pr) as [x [hx ex]].
    destruct (ib _ (@canon_more _ _ _ a pr)) as [y [hy ey]].
    exists (VLIMax x y). split; [now apply wf_pi|now apply vlevel_imax_congr].
Qed.

Theorem canon_typing U G t u :
  nWF U G t u -> exists v, nWF U G (canon t) v /\ vlevel_equiv u v.
Proof.
  intro h. eapply canon_preserves; [exact h|].
  intros i v lk wv. exists v. split; [exact lk|]. split; [exact wv|apply vlevel_equiv_refl].
Qed.

Theorem canon_lean L U G t u :
  nWF U G t u -> VIsDefEq L U G (raw t) (raw (canon t)) (VSort u).
Proof.
  intro wt. destruct (canon_typing wt) as [v [wc _]].
  apply (match_typed _ _ _ _ _ _ _ wt wc). apply canon_exact.
  now rewrite canon_idempotent.
Qed.

Print Assumptions canonical_comparison.
Print Assumptions canon_typing.
Print Assumptions canon_lean.

Lemma plain_infer E U G H t u :
  nWF U G t u -> tracks G H -> Infer E H (plain t) (ESort (con u)).
Proof.
  intro wt. revert H. induction wt as [G l wl|G i l wl lk|G a b u v wa ia wb ib];
    intros H tr.
  - apply Infer_sort.
  - exact (@Infer_bvar E H _ _ (tr _ _ (lookup_sort _ _ _ lk _ eq_refl))).
  - eapply Infer_pi; [exact (ia H tr)|apply Red_refl| |apply Red_refl].
    apply ib. now apply track_more.
Qed.

Theorem canon_plain_typed E U G H t u :
  nWF U G t u -> tracks G H ->
  exists v, Infer E H (plain (canon t)) (ESort (con v)) /\ vlevel_equiv u v.
Proof.
  intros wt tr. destruct (canon_typing wt) as [v [wc ev]].
  exists v. split; [exact (plain_infer E wc tr)|exact ev].
Qed.

Theorem canon_seen_typed E U G K t u :
  nWF U G t u -> eReady (length G) K ->
  exists v, Infer E K (seen (canon t)) (ESort v).
Proof.
  intros wt ok. destruct (canon_typing wt) as [v [wc _]].
  exact (seen_infer E _ _ _ (wf_scope _ _ _ _ wc) ok).
Qed.

Lemma sync_canon t s : Sync (plain (canon t)) (plain (canon s)) -> Match t s.
Proof.
  intro h. apply canon_exact. pose proof (sync_match _ _ h) as m.
  apply canon_exact in m. now rewrite !canon_idempotent in m.
Qed.

Theorem plain_exact E U G H t s u v :
  nWF U G t u -> nWF U G s v -> tracks G H ->
  (DefEq E H (plain (canon t)) (plain (canon s)) <-> Match t s).
Proof.
  intros wt ws tr. split.
  - intro h. destruct (canon_typing wt) as [x [wx _]].
    destruct (canon_typing ws) as [y [wy _]].
    apply sync_canon, (kernel_sync _ _ _ _ h);
      [exact (plain_safe _ _ _ _ _ wx tr)|exact (plain_safe _ _ _ _ _ wy tr)].
  - intro h. rewrite (proj2 (canon_exact _ _) h). apply DefEq_refl.
Qed.

Theorem seen_exact E U G K t s u v :
  nWF U G t u -> nWF U G s v -> eReady (length G) K ->
  (DefEq E K (seen (canon t)) (seen (canon s)) <-> Match t s).
Proof.
  intros wt ws ok. split.
  - intro h. destruct (canon_typing wt) as [x [wx _]].
    destruct (canon_typing ws) as [y [wy _]].
    apply sync_canon, (proj1 (sync_seen _ _)), (kernel_sync _ _ _ _ h).
    + exact (seen_safe _ _ _ (wf_scope _ _ _ _ wx) ok).
    + exact (seen_safe _ _ _ (wf_scope _ _ _ _ wy) ok).
  - intro h. rewrite (proj2 (canon_exact _ _) h). apply DefEq_refl.
Qed.

Theorem lean_plain_exact L E U G H t s u v :
  Pull L venv_empty -> VCtxWF L U G -> nWF U G t u -> nWF U G s v -> tracks G H ->
  (VIsDefEqU L U G (raw t) (raw s) <->
   DefEq E H (plain (canon t)) (plain (canon s))).
Proof.
  intros sim wg wt ws tr. rewrite (pull_exact sim wg wt ws). symmetry.
  exact (plain_exact E wt ws tr).
Qed.

Theorem lean_seen_exact L E U G t s u v :
  Pull L venv_empty -> VCtxWF L U G -> nWF U G t u -> nWF U G s v ->
  (VIsDefEqU L U G (raw t) (raw s) <->
   DefEq E (ecx (length G)) (seen (canon t)) (seen (canon s))).
Proof.
  intros sim wg wt ws. rewrite (pull_exact sim wg wt ws). symmetry.
  exact (seen_exact E wt ws (eReady_ecx _)).
Qed.

Print Assumptions canon_plain_typed.
Print Assumptions canon_seen_typed.
Print Assumptions lean_plain_exact.
Print Assumptions lean_seen_exact.
