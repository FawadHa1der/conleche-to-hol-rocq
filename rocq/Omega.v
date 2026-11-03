(** Infinity and recursion, derived from the primitive universe chain.
    Corresponds to SetTheory/Derive/{Omega,Natrec}.lean at UPSTREAM.lock.json.
    These constructions are not yet the checker's installed Nat block. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive.
Set Implicit Arguments.

Module Ordinals.
Module P := ConLeche.Primitive.Primitive.
Section Derived.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Local Notation "x ∈ y" := (P.mem C x y) (at level 50).
Local Notation E := (P.empty C M).

Definition vsucc n := P.union C (P.pair C n (P.sing C n)).
Lemma mem_vsucc : forall z n, z ∈ vsucc n <-> z ∈ n \/ z = n.
Proof.
  intros z n; unfold vsucc; rewrite (P.union_spec H); split.
  - intros [y [hy hz]]; apply (P.pair_spec H) in hy as [-> | ->]; auto.
    right; now apply (P.mem_sing H) in hz.
  - intros [hz| ->].
    + exists n; split; [apply (P.pair_spec H); auto|exact hz].
    + exists (P.sing C n); split; [apply (P.pair_spec H); auto|].
      apply (P.mem_sing H); reflexivity.
Qed.
Lemma self_mem_vsucc : forall n, n ∈ vsucc n.
Proof. intro n; apply mem_vsucc; auto. Qed.
Lemma vsucc_ne_empty : forall n, vsucc n <> E.
Proof.
  intros n heq; pose proof (self_mem_vsucc n) as hn; rewrite heq in hn.
  exact (P.not_mem_empty M H n hn).
Qed.
Definition InductiveSet i := E ∈ i /\ forall n, n ∈ i -> vsucc n ∈ i.
Lemma tg_inductive : forall u a, P.TG C u -> a ∈ u -> InductiveSet u.
Proof.
  intros u a hu ha; split.
  - eapply P.tg_empty_mem; eauto.
  - intros n hn; unfold vsucc; eapply (P.tg_union_mem M H); [exact hu|].
    eapply (P.tg_pair_mem M H); [exact hu|exact hn|].
    eapply (P.tg_sing_mem M H); eauto.
Qed.
Lemma chain_one_inductive : InductiveSet (P.chain C 1).
Proof. eapply tg_inductive; [apply (P.chain_tg H)|apply (P.chain_mem H)]. Qed.
Definition omega := P.sep C M (P.chain C 1) (fun n => forall i, InductiveSet i -> n ∈ i).
Lemma mem_omega : forall n, n ∈ omega <-> forall i, InductiveSet i -> n ∈ i.
Proof.
  intro n; unfold omega; rewrite (P.mem_sep M H); split; [tauto|].
  intro hn; split; [apply hn; exact chain_one_inductive|exact hn].
Qed.
Lemma omega_inductive : InductiveSet omega.
Proof.
  split; [apply mem_omega; intros i [hi _]; exact hi|].
  intros n hn; apply mem_omega; intros i [hi hs]. apply hs.
  exact (proj1 (mem_omega n) hn i (conj hi hs)).
Qed.
Lemma empty_mem_omega : E ∈ omega.
Proof. exact (proj1 omega_inductive). Qed.
Lemma vsucc_mem_omega : forall n, n ∈ omega -> vsucc n ∈ omega.
Proof. exact (proj2 omega_inductive). Qed.
Fixpoint vnat k := match k with 0 => E | S n => vsucc (vnat n) end.
Lemma vnat_mem_omega : forall k, vnat k ∈ omega.
Proof. induction k; simpl; [exact empty_mem_omega|apply vsucc_mem_omega; exact IHk]. Qed.
Lemma mem_omega_iff : forall n, n ∈ omega <-> exists k, n = vnat k.
Proof.
  intro n; split.
  - intro hn.
    assert (hi : InductiveSet (P.sep C M omega (fun x => exists k, x = vnat k))).
    { split.
      - apply (P.mem_sep M H); split; [exact empty_mem_omega|exists 0; reflexivity].
      - intros x hx; apply (P.mem_sep M H) in hx as [hx [k ->]].
        apply (P.mem_sep M H); split; [apply vsucc_mem_omega; exact hx|exists (S k); reflexivity]. }
    pose proof (proj1 (mem_omega n) hn _ hi) as hsep.
    apply (P.mem_sep M H) in hsep; tauto.
  - intros [k ->]; apply vnat_mem_omega.
Qed.
Lemma vnat_mem_of_lt : forall k l, k < l -> vnat k ∈ vnat l.
Proof.
  intros k l; induction l; intro hlt; [lia|]. simpl; apply mem_vsucc.
  destruct (Nat.eq_dec k l) as [->|hne]; [auto|left; apply IHl; lia].
Qed.
Lemma vnat_inj : forall k l, vnat k = vnat l -> k = l.
Proof.
  intros k l heq; destruct (Nat.lt_trichotomy k l) as [hlt|[he|hgt]]; auto.
  - pose proof (vnat_mem_of_lt hlt) as hm. rewrite heq in hm.
    exfalso; exact (P.not_mem_self H _ hm).
  - pose proof (vnat_mem_of_lt hgt) as hm. rewrite heq in hm.
    exfalso; exact (P.not_mem_self H _ hm).
Qed.
Lemma mem_vnat : forall l z, z ∈ vnat l <-> exists k, k < l /\ z = vnat k.
Proof.
  induction l; intro z; simpl.
  - split; [intro hz; exfalso; exact (P.not_mem_empty M H z hz)|intros [k [hk _]]; lia].
  - rewrite mem_vsucc, IHl. split.
    + intros [[k [hk ->]]| ->]; [exists k|exists l]; split; auto; lia.
    + intros [k [hk ->]]. destruct (Nat.eq_dec k l) as [->|hne]; [auto|].
      left; exists k; split; [lia|reflexivity].
Qed.
Lemma vnat_transitive : forall n y z, y ∈ vnat n -> z ∈ y -> z ∈ vnat n.
Proof.
  intros n y z hy hz; apply mem_vnat in hy as [k [hk ->]].
  apply mem_vnat in hz as [l [hl ->]]. apply vnat_mem_of_lt; lia.
Qed.
Lemma omega_induction : forall (pred : V -> Prop), pred E ->
  (forall n, n ∈ omega -> pred n -> pred (vsucc n)) ->
  forall n, n ∈ omega -> pred n.
Proof.
  intros pred hz hs n hn; apply mem_omega_iff in hn as [k ->].
  induction k; simpl; [exact hz|apply hs; [apply vnat_mem_omega|exact IHk]].
Qed.
Lemma omega_mem_universe : forall u, P.TG C u -> P.chain C 1 ∈ u -> omega ∈ u.
Proof. intros u hu h1; unfold omega; eapply (P.tg_sep_mem M H); eauto. Qed.
Lemma omega_mem_tg : forall n, n <> 0 -> omega ∈ P.tg C M n.
Proof.
  intros [|n] hn; [contradiction|]. simpl; apply omega_mem_universe.
  - apply (P.chain_tg H).
  - apply (P.chain_mem_lt H); lia.
Qed.

Fixpoint natIter z s k := match k with
  | 0 => z
  | S k' => P.app C M (P.app C M s (vnat k')) (natIter z s k')
  end.
(** Choosing the value, rather than a meta-level Nat, only needs the same
    selection operator on V already used by the primitive foundation. *)
Definition natrec z s n :=
  if P.decide M (exists k, n = vnat k) then
    P.select M (fun value => exists k, n = vnat k /\ value = natIter z s k)
  else E.
Lemma natrec_vnat : forall z s k, natrec z s (vnat k) = natIter z s k.
Proof.
  intros z s k; unfold natrec; destruct (P.decide M (exists j, vnat k = vnat j)) as [he|hn].
  - assert (hex : exists value, exists j, vnat k = vnat j /\ value = natIter z s j).
    { exists (natIter z s k), k; auto. }
    destruct (P.select_spec M _ hex) as [j [hj hv]].
    apply vnat_inj in hj; now subst j.
  - exfalso; apply hn; exists k; reflexivity.
Qed.
Lemma natrec_empty : forall z s, natrec z s E = z.
Proof. intros; change (natrec z s (vnat 0) = z); rewrite natrec_vnat; reflexivity. Qed.
Lemma natrec_vsucc : forall z s n, n ∈ omega ->
  natrec z s (vsucc n) = P.app C M (P.app C M s n) (natrec z s n).
Proof.
  intros z s n hn; apply mem_omega_iff in hn as [k ->].
  change (natrec z s (vnat (S k)) = P.app C M (P.app C M s (vnat k)) (natrec z s (vnat k))).
  rewrite !natrec_vnat; reflexivity.
Qed.
Lemma natrec_typed : forall motive z s,
  z ∈ P.app C M motive E ->
  (forall n, n ∈ omega -> forall ih, ih ∈ P.app C M motive n ->
    P.app C M (P.app C M s n) ih ∈ P.app C M motive (vsucc n)) ->
  forall n, n ∈ omega -> natrec z s n ∈ P.app C M motive n.
Proof.
  intros motive z s hz hs n hn; apply mem_omega_iff in hn as [k ->].
  rewrite natrec_vnat; induction k; simpl; [exact hz|].
  apply hs; [apply vnat_mem_omega|exact IHk].
Qed.
Lemma natrec_unique : forall z s (f : V -> V), f E = z ->
  (forall n, n ∈ omega -> f (vsucc n) = P.app C M (P.app C M s n) (f n)) ->
  forall n, n ∈ omega -> f n = natrec z s n.
Proof.
  intros z s f hz hs; apply omega_induction.
  - rewrite natrec_empty; exact hz.
  - intros n hn ih; rewrite hs, natrec_vsucc, ih; auto.
Qed.

End Derived.
End Ordinals.
Print Assumptions Ordinals.mem_omega_iff.
Print Assumptions Ordinals.natrec_typed.
