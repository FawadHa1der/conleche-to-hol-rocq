(** Tagged disjoint sums and countable unions. Sources
    SetModel/{TaggedSum,Iter}.lean at UPSTREAM.lock.json.
    Choosing the fibre VALUE instead of the meta-level numeral keeps
    this construction under exactly the existing Meta V interface. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Sigma Omega NatModel.
Unset Implicit Arguments.
Module TaggedSums.
Module O := Ordinals.
Module S := DependentPairs.
Section Derived.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Local Notation "x ∈ y" := (P.mem C x y) (at level 50).
Local Notation E := (P.empty C M).
Local Notation N := (O.omega C M).
Definition natFibre (f : nat -> V) k :=
  if P.decide M (exists i, k = O.vnat C M i) then
    P.select M (fun value => exists i, k = O.vnat C M i /\ value = f i) else E.
Lemma natFibre_vnat : forall f i, natFibre f (O.vnat C M i) = f i.
Proof.
  intros f i; unfold natFibre; destruct (P.decide M (exists j, O.vnat C M i = O.vnat C M j)) as [he|hn].
  - assert (hex : exists value, exists j, O.vnat C M i = O.vnat C M j /\ value = f j) by (exists (f i),i; auto).
    destruct (P.select_spec M _ hex) as [j [hj hv]]. apply (O.vnat_inj M H) in hj; now subst j.
  - exfalso; apply hn; exists i; reflexivity.
Qed.
Lemma natFibre_of_mem : forall f k, k ∈ N -> exists i, k = O.vnat C M i /\ natFibre f k = f i.
Proof. intros f k hk; apply (O.mem_omega_iff M H) in hk as [i ->]; exists i; split; [reflexivity|apply natFibre_vnat]. Qed.
Lemma natFibre_of_not : forall f k, (~ exists i, k = O.vnat C M i) -> natFibre f k = E.
Proof. intros; unfold natFibre; destruct (P.decide M (exists i, k = O.vnat C M i)); tauto. Qed.
Definition sumSet w f := S.sigmaSet C M w N (natFibre f).
Definition inj i a := P.kpair C (O.vnat C M i) a.
Lemma inj_mem : forall w f i a, w <> 0 -> a ∈ f i -> inj i a ∈ sumSet w f.
Proof.
  intros w f i a hw ha; apply (S.spair_mem C M H); [exact hw|apply (O.vnat_mem_omega M H)|].
  rewrite natFibre_vnat; exact ha.
Qed.
Lemma pt_mem_sumSet_zero : forall f i a, a ∈ f i -> P.pt C M ∈ sumSet 0 f.
Proof.
  intros f i a ha; apply (S.pt_mem_sigma C M H _ _ (O.vnat C M i) a); [apply (O.vnat_mem_omega M H)|].
  rewrite natFibre_vnat; exact ha.
Qed.
Lemma sumSet_elim : forall w f x, w <> 0 -> x ∈ sumSet w f -> exists i a, a ∈ f i /\ x = inj i a.
Proof.
  intros w f x hw hx; apply (S.mem_sigma_elim C M H) in hx as [k [a [hk [ha [_ he]]]]].
  destruct (natFibre_of_mem f k hk) as [i [hki hf]]; rewrite hf in ha; subst k.
  exists i,a; split; [exact ha|exact (he hw)].
Qed.
Lemma sumSet_zero_elim : forall f x, x ∈ sumSet 0 f -> x = P.pt C M /\ exists i a, a ∈ f i.
Proof.
  intros f x hx; pose proof (S.mem_sigma_elim C M H 0 N (natFibre f) x hx) as hsig; destruct hsig as [k [a [hk [ha [he _]]]]].
  destruct (natFibre_of_mem f k hk) as [i [hki hf]]; rewrite hf in ha; split; [exact (he eq_refl)|exists i,a; exact ha].
Qed.
Lemma inj_inj : forall i j a b, inj i a = inj j b -> i = j /\ a = b.
Proof. intros i j a b he; apply (P.kpair_inj H) in he as [he hab]; split; [apply (O.vnat_inj M H); exact he|exact hab]. Qed.
Lemma sumSet_mem_typeU : forall w f, w <> 0 -> (forall i, f i ∈ @typeU V (fromCore C M H) w) ->
  sumSet w f ∈ @typeU V (fromCore C M H) w.
Proof.
  intros w f hw hf; unfold sumSet; rewrite <- (Nat.max_id w) at 1 2.
  apply (S.sigma_mem_typeU C M H).
  - exact (@NatValues.omega_mem_typeU V C M H w hw).
  - intros k hk; destruct (natFibre_of_mem f k hk) as [i [_ ->]]; apply hf.
Qed.
Lemma sumSet_zero_mem_prop : forall f, sumSet 0 f ∈ P.prop C M.
Proof. intro f; apply (S.truthValue_prop C M H). Qed.
Lemma strict_sumSet : forall w f, w <> 0 -> Families.Strict C M (sumSet w f).
Proof. intros w f hw; unfold sumSet; rewrite (S.sigmaSet_pos C M w _ _ hw); apply (S.strict_sigmaPairs C M H). Qed.
Lemma sumSet_regime : forall w f,
  (w = 0 -> sumSet w f ∈ P.prop C M) /\ (w <> 0 -> Families.Strict C M (sumSet w f)).
Proof. intros w f; split; [intro he; subst; apply sumSet_zero_mem_prop|apply strict_sumSet]. Qed.
Lemma empty_constructor_carrier : forall w x, x ∈ sumSet w (fun _ => E) -> False.
Proof.
  intros [|w] x hx.
  - apply sumSet_zero_elim in hx as [_ [i [a ha]]]; exact (P.not_mem_empty M H a ha).
  - apply (sumSet_elim (S w) (fun _ => E) x ltac:(discriminate)) in hx as [i [a [ha _]]]; exact (P.not_mem_empty M H a ha).
Qed.
Lemma distinct_constructor_tags : forall i j a b, i <> j -> inj i a <> inj j b.
Proof. intros i j a b hn he; apply hn; exact (proj1 (inj_inj i j a b he)). Qed.
Definition natUnion f := P.union C (P.image C (natFibre f) N).
Lemma mem_natUnion : forall f x, x ∈ natUnion f <-> exists n, x ∈ f n.
Proof.
  intros f x; unfold natUnion; rewrite (P.union_spec H); split.
  - intros [y [hy hx]]; apply (P.image_spec H) in hy as [k [hk ->]].
    destruct (natFibre_of_mem f k hk) as [i [_ hf]]; rewrite hf in hx; exists i; exact hx.
  - intros [i hx]; exists (natFibre f (O.vnat C M i)); split.
    + apply (P.image_spec H); exists (O.vnat C M i); split; [apply (O.vnat_mem_omega M H)|reflexivity].
    + rewrite natFibre_vnat; exact hx.
Qed.
Lemma natUnion_mem_tg_pos : forall w f, w <> 0 -> (forall n, f n ∈ P.tg C M w) -> natUnion f ∈ P.tg C M w.
Proof.
  intros w f hw hf; unfold natUnion; eapply (P.tg_union_mem M H); [exact (@P.tg_positive V C M H w hw)|].
  eapply (P.tg_image_mem M H); [exact (@P.tg_positive V C M H w hw)|exact (@O.omega_mem_tg V C M H w hw)|].
  intros k hk; destruct (natFibre_of_mem f k hk) as [i [_ ->]]; apply hf.
Qed.
End Derived.
End TaggedSums.
Print Assumptions TaggedSums.sumSet_mem_typeU.
Print Assumptions TaggedSums.natUnion_mem_tg_pos.
