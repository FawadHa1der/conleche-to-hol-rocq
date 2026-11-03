(** Tagged quotients, including the Prop regime, derived from the core.
    Sources: SetTheory/Derive/Quot.lean and SetModel/Value.lean at the
    revision in UPSTREAM.lock.json. Declaration installation remains separate. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge.
Set Implicit Arguments.

Module Quotients.
Section Derived.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y" := (P.mem C x y) (at level 50).

Inductive QuotRel (A R : V) : V -> V -> Prop :=
  | qr_base : forall a b, a ∈ A -> b ∈ A ->
      (exists w, w ∈ app (app R a) b) -> QuotRel A R a b
  | qr_refl : forall a, a ∈ A -> QuotRel A R a a
  | qr_symm : forall a b, QuotRel A R a b -> QuotRel A R b a
  | qr_trans : forall a b c, QuotRel A R a b -> QuotRel A R b c -> QuotRel A R a c.

Lemma QuotRel_carrier : forall A R a b, QuotRel A R a b -> a ∈ A /\ b ∈ A.
Proof. intros A R a b h; induction h; tauto. Qed.
Definition qclass A R a := P.sep C M A (fun b => QuotRel A R a b).
Lemma mem_qclass : forall A R a b, b ∈ qclass A R a <-> b ∈ A /\ QuotRel A R a b.
Proof. intros; apply (P.mem_sep M H). Qed.
Lemma self_mem_qclass : forall A R a, a ∈ A -> a ∈ qclass A R a.
Proof. intros A R a ha; apply mem_qclass; split; [exact ha|apply qr_refl; exact ha]. Qed.
Lemma qclass_eq_of_rel : forall A R a b, QuotRel A R a b -> qclass A R a = qclass A R b.
Proof.
  intros A R a b h; apply (P.ext H); intro z; rewrite !mem_qclass; split; intros [hz hr]; split; auto.
  - eapply qr_trans; [apply qr_symm; exact h|exact hr].
  - eapply qr_trans; [exact h|exact hr].
Qed.
Lemma rel_of_qclass_eq : forall A R a b, a ∈ A ->
  qclass A R a = qclass A R b -> QuotRel A R a b.
Proof.
  intros A R a b ha heq; pose proof (@self_mem_qclass A R a ha) as hm.
  rewrite heq in hm; apply mem_qclass in hm as [_ hr]; apply qr_symm; exact hr.
Qed.
Definition quotClass u A R a := match u with
  | 0 => P.pt C M
  | S _ => P.kpair C (P.empty C M) (qclass A R a)
  end.
Definition quotSet u A R := P.image C (quotClass u A R) A.
Lemma quotClass_mem : forall u A R a, a ∈ A -> quotClass u A R a ∈ quotSet u A R.
Proof. intros; apply (P.image_spec H); exists a; auto. Qed.
Lemma quotClass_surj : forall u A R q, q ∈ quotSet u A R ->
  exists a, a ∈ A /\ q = quotClass u A R a.
Proof. intros; now apply (P.image_spec H) in H0. Qed.
Lemma quotClass_of_mem_pos : forall u u' A R A' R' a,
  u <> 0 -> u' <> 0 -> a ∈ A' -> quotClass u' A' R' a ∈ quotSet u A R ->
  a ∈ A /\ quotClass u' A' R' a = quotClass u A R a.
Proof.
  intros [|u] [|u'] A R A' R' a hu hu' ha hmem; try contradiction.
  destruct (@quotClass_surj (S u) A R (quotClass (S u') A' R' a) hmem) as [b [hb heq]].
  simpl in heq |- *. apply (P.kpair_inj H) in heq as [_ heq].
  pose proof (@self_mem_qclass A' R' a ha) as hm; rewrite heq in hm.
  apply mem_qclass in hm as [haA hrel]. split; [exact haA|].
  f_equal; rewrite heq; apply qclass_eq_of_rel; exact hrel.
Qed.
Lemma quotClass_of_mem : forall u A R A' R' a,
  A ∈ typeU u -> A' ∈ typeU u -> a ∈ A' ->
  quotClass u A' R' a ∈ quotSet u A R ->
  a ∈ A /\ quotClass u A' R' a = quotClass u A R a.
Proof.
  intros [|u] A R A' R' a hA hA' ha hm.
  - destruct (@quotClass_surj 0 A R (quotClass 0 A' R' a) hm) as [b [hb heq]].
    change (A ∈ P.prop C M) in hA; change (A' ∈ P.prop C M) in hA'.
    pose proof (proj1 (P.mem_prop M H A') hA' a ha) as hea.
    pose proof (proj1 (P.mem_prop M H A) hA b hb) as heb.
    split; [now rewrite hea, <- heb|reflexivity].
  - eapply quotClass_of_mem_pos; eauto; discriminate.
Qed.
Lemma quotSound : forall u A R a b w, a ∈ A -> b ∈ A ->
  w ∈ app (app R a) b -> quotClass u A R a = quotClass u A R b.
Proof.
  intros [|u] A R a b w ha hb hw; simpl; [reflexivity|].
  f_equal; apply qclass_eq_of_rel; apply qr_base; auto; exists w; exact hw.
Qed.
Definition qrep u A R q :=
  if P.decide M (exists a, a ∈ A /\ q = quotClass u A R a) then
    P.select M (fun a => a ∈ A /\ q = quotClass u A R a)
  else P.empty C M.
Lemma qrep_spec : forall u A R q, q ∈ quotSet u A R ->
  qrep u A R q ∈ A /\ q = quotClass u A R (qrep u A R q).
Proof.
  intros u A R q hq; unfold qrep.
  destruct (P.decide M (exists a, a ∈ A /\ q = quotClass u A R a)) as [he|hn].
  - apply (P.select_spec M); exact he.
  - exfalso; apply hn; now apply quotClass_surj in hq.
Qed.
Definition Invariant A R f := forall a b, a ∈ A -> b ∈ A ->
  (exists w, w ∈ app (app R a) b) -> app f a = app f b.
Lemma app_eq_of_rel : forall A R f, Invariant A R f ->
  forall a b, QuotRel A R a b -> app f a = app f b.
Proof.
  intros A R f hinv a b hr; induction hr; [apply hinv; auto|reflexivity|symmetry; exact IHhr|].
  now rewrite IHhr1, IHhr2.
Qed.
Lemma app_eq_of_quotClass_eq : forall u A R f a b,
  A ∈ typeU u -> a ∈ A -> b ∈ A -> Invariant A R f ->
  quotClass u A R a = quotClass u A R b -> app f a = app f b.
Proof.
  intros [|u] A R f a b hA ha hb hi hq.
  - change (A ∈ P.prop C M) in hA.
    rewrite (proj1 (P.mem_prop M H A) hA a ha), (proj1 (P.mem_prop M H A) hA b hb); reflexivity.
  - simpl in hq; apply (P.kpair_inj H) in hq as [_ hq].
    eapply app_eq_of_rel; [exact hi|eapply rel_of_qclass_eq; eauto].
Qed.
Lemma strict_quotSet : forall u A R, u <> 0 -> Strict (quotSet u A R).
Proof.
  intros [|u] A R hu; [contradiction|]. split.
  - intro heq.
    assert (hm : P.ptTag C M ∈ quotSet (S u) A R).
    { rewrite heq; apply (P.pt_inhabited M H). }
    destruct (@quotClass_surj (S u) A R _ hm) as [a [_ he]]. simpl in he.
    exact (P.tag_ne_kpair M H _ _ he).
  - intro hm; destruct (@quotClass_surj (S u) A R _ hm) as [a [_ he]]. simpl in he.
    exact (P.pt_ne_kpair M H _ _ he).
Qed.
Lemma quotSet_mem_typeU : forall u A R, A ∈ typeU u -> quotSet u A R ∈ typeU u.
Proof.
  intros [|u] A R ha.
  - change (quotSet 0 A R ∈ P.prop C M); apply (P.mem_prop M H).
    intros z hz; destruct (@quotClass_surj 0 A R z hz) as [a [_ ->]]; reflexivity.
  - apply (proj2 (@mem_typeU_pos V ST (S u) (quotSet (S u) A R) ltac:(discriminate))). split.
    + pose proof (@mem_univ_of_mem_typeU V ST (S u) A ha) as hat.
      change (quotSet (S u) A R ∈ P.tg C M (S u)).
      unfold quotSet; eapply (P.tg_image_mem M H); [apply (P.chain_tg H)|exact hat|].
      intros a haA; simpl; eapply (P.tg_kpair_mem M H).
      * apply (P.chain_tg H).
      * eapply (P.tg_empty_mem M H); [apply (P.chain_tg H)|exact hat].
      * unfold qclass; eapply (P.tg_sep_mem M H); [apply (P.chain_tg H)|exact hat].
    + right; apply strict_quotSet; discriminate.
Qed.

(** The live checker abstraction operator is used here, after construction
    of its interface from the core. This is the SetModel/Value lift. *)
Definition quotLiftR u A R f := lamV (quotSet u A R) (fun q => app f (qrep u A R q)).
Lemma quotLiftR_app : forall u A R f q, q ∈ quotSet u A R ->
  app (quotLiftR u A R f) q = app f (qrep u A R q).
Proof.
  intros u A R f q hq; unfold quotLiftR.
  exact (@app_lamV V ST (fun x => app f (qrep u A R x)) (quotSet u A R) q hq).
Qed.
Lemma quotLiftR_mem : forall u A R f B,
  f ∈ piV A (fun _ => B) -> IsTy B -> quotLiftR u A R f ∈ piV (quotSet u A R) (fun _ => B).
Proof.
  intros u A R f B hf hB; unfold quotLiftR.
  apply (@lamV_mem V ST (quotSet u A R) (fun x => app f (qrep u A R x)) (fun _ => B)); [|auto].
  intros q hq; exact (@app_mem_piV V ST A f (qrep u A R q) (fun _ => B)
    hf (proj1 (@qrep_spec u A R q hq))).
Qed.
Lemma quotLiftR_beta : forall u A R f a,
  A ∈ typeU u -> a ∈ A -> Invariant A R f ->
  app (quotLiftR u A R f) (quotClass u A R a) = app f a.
Proof.
  intros u A R f a hA ha hi.
  pose proof (@quotClass_mem u A R a ha) as hm; rewrite (@quotLiftR_app u A R f (quotClass u A R a) hm).
  destruct (@qrep_spec u A R (quotClass u A R a) hm) as [hr heq].
  eapply app_eq_of_quotClass_eq; eauto; symmetry; exact heq.
Qed.

End Derived.
End Quotients.
Print Assumptions Quotients.quotSet_mem_typeU.
Print Assumptions Quotients.quotLiftR_beta.
