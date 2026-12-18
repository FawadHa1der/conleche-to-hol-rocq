(** Soundness of the paired observer through both typing interfaces.
    The tested context uses two Prop declarations per source binder.
    It is an auxiliary context, not the original source valuation. *)
From Stdlib Require Import List Arith PeanoNat Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping.
From ConLeche Require Import SetTheory Syntax Denotes Semantics Kernel.
From Joint Require Import UniverseBridge ConObserve TaggedKernel
  Nest NestModel NestProbes.
Import ListNotations.
Unset Implicit Arguments.

Definition eReady (k : nat) (H : list Expr) :=
  forall i, i < k -> nth_error H (slot i) = Some (ESort LZero).

Lemma eReady_more k H A :
  eReady k H -> eReady (S k) (ESort LZero :: A :: H).
Proof. intros hr [|i] h; [reflexivity|]. cbn [slot nth_error]. apply hr. lia. Qed.

Fixpoint ecx (k : nat) : list Expr :=
  match k with
  | 0 => []
  | S n => ESort LZero :: ESort LZero :: ecx n
  end.

Fixpoint vcx (k : nat) : list VExpr :=
  match k with
  | 0 => []
  | S n => VSort VLZero :: VSort VLZero :: vcx n
  end.

Lemma eReady_ecx k : eReady k (ecx k).
Proof. induction k; [intros i hi; lia|now apply eReady_more]. Qed.

Lemma ready_vcx k : ready k (vcx k).
Proof. induction k; [intros i hi; lia|now apply ready_more]. Qed.

Section Infer.
Variable E : Env.
Local Definition issort G t := exists u, Infer E G t (ESort u).

Local Lemma is_pi G a b : issort G a -> issort (a :: G) b -> issort G (EForall a b).
Proof.
  intros [u hu] [v hv]. exists (LIMax u v).
  eapply Infer_pi; [exact hu|apply Red_refl|exact hv|apply Red_refl].
Qed.

Local Lemma is_pred G a : issort G a -> issort G (ePred a).
Proof. intro h. apply is_pi; [exact h | eexists; apply Infer_sort]. Qed.

Local Lemma is_observe G a b :
  issort G a -> issort (a :: G) b -> issort G (eObserve a b).
Proof. intros ha hb. apply is_pi; [exact ha| now apply is_pred, is_pred]. Qed.

Local Lemma is_tag G : issort G (ePred eBottom).
Proof.
  apply is_pred, is_pi; [eexists; apply Infer_sort|].
  exists LZero. exact (@Infer_bvar E (ESort LZero :: G) 0 (ESort LZero) eq_refl).
Qed.

Theorem seen_infer t k H :
  scope k t -> eReady k H -> exists u, Infer E H (seen t) (ESort u).
Proof.
  revert k H. induction t as [u|i|a ia b ib]; intros k H ht hr.
  - apply is_observe; [apply is_tag|eexists; apply Infer_sort].
  - apply is_observe; [apply is_tag|].
    exists LZero. exact (@Infer_bvar E (ePred eBottom :: H) (S (slot i))
                          (ESort LZero) (hr i ht)).
  - destruct ht as [ha hb]. apply is_observe; [exact (ia _ _ ha hr)|].
    apply is_observe; [eexists; apply Infer_sort|].
    apply (ib (S k)); [exact hb|now apply eReady_more].
Qed.

End Infer.

Section Transfer.
Context {V : Type} `{ST : SetTheory V}.
Variable E : Env.
Variable M : EnvModel E.

Lemma ecx_sat phi k sig :
  (forall i, sig i ∈ˢ typeU 0) -> Sat (em_cval M) E phi (ecx k) sig.
Proof.
  revert sig. induction k as [|k ih]; intros sig hs; [exact I|].
  cbn [ecx Sat]. repeat split; first [now apply ih; intros i; apply hs
    |apply IsTy_typeU|apply hs].
Qed.

Definition expand (r : nat -> V) i := r (i / 2).

Lemma expand_slot r i : expand r (slot i) = r i.
Proof. unfold expand. rewrite slot_double, Nat.mul_comm, Nat.div_mul; [reflexivity|lia]. Qed.

Lemma seen_readable phi G k t sig :
  scope k t -> eReady k G -> Sat (em_cval M) E phi G sig ->
  WellDenoted (em_cval M) E phi sig (seen t) /\
  interp (em_cval M) E phi sig (seen t) <> pt.
Proof.
  intros ht hr hs. destruct (seen_infer E t k G ht hr) as [u hu].
  split; [exact (proj1 (infer_sound E M phi G _ _ hu sig hs))|].
  apply IsTy_ne_pt. destruct t; apply IsTy_piV.
Qed.

Theorem seen_semantic k t s :
  scope k t -> scope k s ->
  DefEq E (ecx k) (seen t) (seen s) ->
  forall ls rho, (forall i, rho i ∈ˢ typeU 0) ->
     den ls rho t = den ls rho s.
Proof.
  intros ht hs he ls rho hr. set (sig := expand rho).
  pose proof (ecx_sat (UniverseBridge.env ls) k sig (fun i => hr (i / 2))) as sat.
  destruct (seen_readable _ _ k t _ ht (eReady_ecx k) sat) as [d1 p1].
  destruct (seen_readable _ _ k s _ hs (eReady_ecx k) sat) as [d2 p2].
  pose proof (defeq_sound E M (UniverseBridge.env ls) _ _ _ he sig sat d1 d2 p1 p2) as hv.
  rewrite !seen_interp in hv.
  rewrite (den_ext ls t (fun i => sig (slot i)) rho (expand_slot rho)),
          (den_ext ls s (fun i => sig (slot i)) rho (expand_slot rho)) in hv.
  exact hv.
Qed.

Theorem kernel_semantic_to_lean L U G t s u v :
  nWF U G t u -> nWF U G s v ->
  DefEq E (ecx (length G)) (seen t) (seen s) ->
  VIsDefEq L U G (raw t) (raw s) (VSort u).
Proof.
  intros wt ws he. apply (match_typed _ _ _ _ _ _ _ wt ws).
  pose proof (wf_scope _ _ _ _ wt) as st. pose proof (wf_scope _ _ _ _ ws) as ss.
  apply (proj1 (logarithmic_exact _ _ _ st ss)).
  intros ls p _. exact (seen_semantic _ _ _ st ss he ls (bit p) (bit_valid p)).
Qed.

End Transfer.

Print Assumptions seen_infer.
Print Assumptions seen_semantic.
Print Assumptions kernel_semantic_to_lean.
