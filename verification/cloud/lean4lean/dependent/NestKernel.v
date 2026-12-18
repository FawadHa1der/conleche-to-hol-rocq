(** Exact operational transfer, with no model hypothesis. The accepted
    comparisons at leaves may have either orientation, independently
    for each leaf. We never assume transitivity or completeness of
    ConLeche's universe comparison. *)
From Stdlib Require Import List Arith PeanoNat Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping.
From ConLeche Require Import Syntax LevelCompare Kernel.
From Joint Require Import UniverseBridge RelationalProbe ConObserve
  TaggedKernel Nest NestTransfer.
Import UniverseCompare ListNotations.
Unset Implicit Arguments.

Fixpoint Safe (G : list Expr) (a : Expr) : Prop :=
  match a with
  | ESort _ => True
  | EBVar i => exists u, nth_error G i = Some (ESort u)
  | EForall x y => Safe G x /\ Safe (x :: G) y
  | _ => False
  end.

Fixpoint Sync (a b : Expr) : Prop :=
  match a, b with
  | ESort u, ESort v => acceptEquiv u v = true \/ acceptEquiv v u = true
  | EBVar i, EBVar j => i = j
  | EForall a b, EForall c d => Sync a c /\ Sync b d
  | _, _ => False
  end.

Lemma sync_refl G a : Safe G a -> Sync a a.
Proof.
  revert G. induction a; intros G h; try contradiction; cbn [Sync].
  - reflexivity.
  - left. apply acceptEquiv_true. apply isEquiv_refl.
  - destruct h as [ha hb]. split; [now apply (IHa1 G)|now apply (IHa2 (a1 :: G))].
Qed.

Lemma sync_sym a b : Sync a b -> Sync b a.
Proof.
  revert b. induction a; intros b; destruct b; cbn [Sync]; try tauto.
  - intros h. symmetry. exact h.
  - intros [h k]. split; [now apply IHa1|now apply IHa2].
Qed.

Definition keeps_sorts (G H : list Expr) :=
  forall i u, nth_error G i = Some (ESort u) -> exists v, nth_error H i = Some (ESort v).

Lemma keeps_more G H a b :
  keeps_sorts G H -> Sync a b -> keeps_sorts (a :: G) (b :: H).
Proof.
  intros h s [|i] u hu; [|exact (h i u hu)].
  cbn [nth_error] in hu. injection hu as hu. subst.
  destruct b; try contradiction. eexists. reflexivity.
Qed.

Lemma safe_keeps a G H : Safe G a -> keeps_sorts G H -> Safe H a.
Proof.
  revert G H. induction a; intros G H h k; try contradiction; [|exact I|].
  - destruct h as [u hu]. exact (k _ _ hu).
  - destruct h as [ha hb]. split; [now apply (IHa1 G)|].
    apply (IHa2 (_ :: G) _ hb). apply keeps_more; [exact k|now apply (sync_refl G)].
Qed.

Theorem safe_infer E G a : Safe G a -> exists u, Infer E G a (ESort u).
Proof.
  revert G. induction a; intros G h; try contradiction.
  - destruct h as [u hu]. exists u. exact (@Infer_bvar E G _ _ hu).
  - eexists. apply Infer_sort.
  - destruct h as [ha hb]. destruct (IHa1 G ha) as [u hu].
    destruct (IHa2 (_ :: G) hb) as [v hv]. exists (LIMax u v).
    eapply Infer_pi; [exact hu|apply Red_refl|exact hv|apply Red_refl].
Qed.

Local Lemma safe_sort E G a t :
  Safe G a -> Infer E G a t -> exists u, t = ESort u.
Proof.
  intros h ht. inversion ht; subst; try contradiction; try (eexists; reflexivity).
  destruct h as [u hu].
  match goal with he : nth_error G _ = Some _ |- _ =>
    assert (A = ESort u) by congruence; subst; exists u; reflexivity
  end.
Qed.

Local Lemma safe_red E G a b : Red E G a b -> Safe G a -> b = a.
Proof.
  intro hr. induction hr; intro h; try contradiction.
  - reflexivity.
  - specialize (IHhr1 h). subst. now apply IHhr2.
Qed.

Theorem kernel_sync E G a b :
  DefEq E G a b -> Safe G a -> Safe G b -> Sync a b.
Proof.
  intro h. induction h; intros ha hb; try contradiction.
  - now apply (sync_refl Gamma).
  - now apply sync_sym, IHh.
  - pose proof (safe_red E Gamma a a' H ha). subst. now apply IHh.
  - now left.
  - destruct ha as [ha ha']. destruct hb as [hb hb'].
    specialize (IHh1 ha hb). split; [exact IHh1|].
    apply IHh2; [|exact hb']. eapply safe_keeps; [exact ha'|].
    apply keeps_more; [|exact IHh1].
    intros i u hu. now exists u.
  - destruct (safe_sort E Gamma a ta ha H) as [v ->].
    pose proof (sort_type _ _ _ _ H0). subst tta.
    pose proof (rigid_red _ _ _ _ H1 I) as hu. injection hu as hu. subst u.
    pose proof (acceptEquiv_sound _ _ (fun _ => 0) H2). discriminate.
Qed.

Theorem sync_kernel E G a b : Sync a b -> DefEq E G a b.
Proof.
  revert G b. induction a; intros G b; destruct b; intro h; try contradiction.
  - cbn [Sync] in h. subst. apply DefEq_refl.
  - apply defeq_sorts_iff. exact h.
  - destruct h as [ha hb]. apply DefEq_pi; [now apply IHa1|now apply IHa2].
Qed.

(** The source and target open contexts need only agree on the actual
    sort declarations used by this fragment. *)
Definition tracks (G : list VExpr) (H : list Expr) :=
  forall i u, nth_error G i = Some (VSort u) ->
               nth_error H i = Some (ESort (con u)).

Lemma track_more G H a :
  tracks G H -> tracks (raw a :: G) (plain a :: H).
Proof.
  intros tr [|i] u hu; [|exact (tr i u hu)].
  destruct a; cbn [raw nth_error] in hu; inversion hu. reflexivity.
Qed.

Lemma lookup_sort G i t :
  VLookup G i t -> forall u, t = VSort u -> nth_error G i = Some (VSort u).
Proof.
  induction 1 as [a G|a G i b lk ih]; intros u hu.
  - destruct a; inversion hu; reflexivity.
  - apply ih. destruct b; inversion hu; reflexivity.
Qed.

Theorem plain_safe U G H t u :
  nWF U G t u -> tracks G H -> Safe H (plain t).
Proof.
  intro h. revert H. induction h as [G l wl|G i l wl lk|G a b u v wa ia wb ib];
    intros H tr.
  - exact I.
  - exists (con l). apply tr. exact (lookup_sort G i _ lk _ eq_refl).
  - split; [now apply ia|]. apply ib. now apply track_more.
Qed.

Theorem seen_safe k H t : scope k t -> eReady k H -> Safe H (seen t).
Proof.
  revert k H. induction t as [u|i|a ia b ib]; intros k H ht hr.
  - repeat split. now exists LZero.
  - repeat split; [now exists LZero|]. exists LZero. exact (hr i ht).
  - destruct ht as [ha hb]. split; [exact (ia _ H ha hr)|].
    cbn [seen Safe eObserve ePred]. repeat split.
    exact (ib _ _ hb (eReady_more k H (seen a) hr)).
Qed.

Lemma sync_observe a b c d :
  Sync (eObserve a b) (eObserve c d) <-> Sync a c /\ Sync b d.
Proof.
  cbn [eObserve ePred Sync].
  pose proof (sync_refl [] (ESort LZero) I) as h. cbn [Sync] in h. tauto.
Qed.

Lemma tag_distinct a : ~ Sync (ePred eBottom) (seen a).
Proof. destruct a; cbn [seen eMark ePred eObserve Sync]; tauto. Qed.

Theorem sync_seen t s : Sync (seen t) (seen s) <-> Sync (plain t) (plain s).
Proof.
  revert s. induction t as [u|i|a ia b ib]; intros [v|j|c d];
    cbn [plain seen]; try unfold eMark; rewrite sync_observe; cbn [Sync].
  - assert (h : Sync (ePred eBottom) (ePred eBottom)).
    { apply (sync_refl []). repeat split. now exists LZero. }
    tauto.
  - tauto.
  - pose proof (tag_distinct c). tauto.
  - tauto.
  - assert (h : Sync (ePred eBottom) (ePred eBottom)).
    { apply (sync_refl []). repeat split. now exists LZero. }
    rewrite !slot_double. intuition lia.
  - pose proof (tag_distinct c). tauto.
  - split; [intros [h _]; exact (tag_distinct a (sync_sym _ _ h)) | contradiction].
  - split; [intros [h _]; exact (tag_distinct a (sync_sym _ _ h)) | contradiction].
  - rewrite sync_observe, ia, ib.
    pose proof (sync_refl [] (ESort LZero) I) as h. tauto.
Qed.

Theorem sync_match t s : Sync (plain t) (plain s) -> Match t s.
Proof.
  revert s. induction t as [u|i|a ia b ib]; intros [v|j|c d]; cbn [Sync plain Match];
    try contradiction.
  - intros [h|h] ls; rewrite <- !con_eval.
    + now apply acceptEquiv_sound.
    + symmetry. now apply acceptEquiv_sound.
  - exact (fun h => h).
  - intros [h k]. split; [now apply ia|now apply ib].
Qed.

Theorem observation_operational E E' G H K U t s u v :
  nWF U G t u -> nWF U G s v -> tracks G H -> eReady (length G) K ->
  (DefEq E H (plain t) (plain s) <-> DefEq E' K (seen t) (seen s)).
Proof.
  intros wt ws tr hr. split; intro h; apply sync_kernel.
  - apply sync_seen. apply (kernel_sync _ _ _ _ h).
    + exact (plain_safe _ _ _ _ _ wt tr).
    + exact (plain_safe _ _ _ _ _ ws tr).
  - apply (proj1 (sync_seen _ _)). apply (kernel_sync _ _ _ _ h).
    + exact (seen_safe _ _ _ (wf_scope _ _ _ _ wt) hr).
    + exact (seen_safe _ _ _ (wf_scope _ _ _ _ ws) hr).
Qed.

Theorem plain_to_lean E L U G H t s u v :
  nWF U G t u -> nWF U G s v -> tracks G H ->
  DefEq E H (plain t) (plain s) ->
  VIsDefEq L U G (raw t) (raw s) (VSort u).
Proof.
  intros wt ws tr he. apply (match_typed _ _ _ _ _ _ _ wt ws). apply sync_match.
  exact (kernel_sync _ _ _ _ he (plain_safe _ _ _ _ _ wt tr) (plain_safe _ _ _ _ _ ws tr)).
Qed.

Theorem seen_to_lean E L U G K t s u v :
  nWF U G t u -> nWF U G s v -> eReady (length G) K ->
  DefEq E K (seen t) (seen s) ->
  VIsDefEq L U G (raw t) (raw s) (VSort u).
Proof.
  intros wt ws hr he. apply (match_typed _ _ _ _ _ _ _ wt ws). apply sync_match.
  apply (proj1 (sync_seen _ _)). apply (kernel_sync _ _ _ _ he).
  - exact (seen_safe _ _ _ (wf_scope _ _ _ _ wt) hr).
  - exact (seen_safe _ _ _ (wf_scope _ _ _ _ ws) hr).
Qed.

Print Assumptions kernel_sync.
Print Assumptions observation_operational.
Print Assumptions plain_to_lean.
Print Assumptions seen_to_lean.
