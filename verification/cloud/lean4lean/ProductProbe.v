From ConLeche Require Import SetTheory.
From Joint Require Import ProductBoundary.
Set Implicit Arguments.
(** An injective observation of the semantic inputs of piV.
    The observation lives at the meta-level. This does not change
    ConLeche evaluation or postulate a term implementing the observation. *)
Section Probe.
Context {V : Type} `{ST : SetTheory V}.

Definition observe_product (A : V) (B : V -> V) :=
  piV A (fun x => upair empty (B x)).

Lemma probe_pair_injective (x y : V) :
  upair empty x = upair empty y -> x = y.
Proof.
  intro He.
  assert (Hx : x ∈ˢ upair empty y) by (rewrite <- He; apply mem_upair; now right).
  assert (Hy : y ∈ˢ upair empty x) by (rewrite He; apply mem_upair; now right).
  apply mem_upair in Hx, Hy. intuition congruence.
Qed.

Lemma probe_occupied (A : V) (B : V -> V) :
  exists f, f ∈ˢ observe_product A B.
Proof.
  unfold observe_product.
  destruct (classic_em (isPropFibres A (fun x => upair empty (B x)))) as [Hp | Hp].
  - rewrite (piV_true Hp). exists pt. apply pt_mem_truthVal. intros x Hx.
    exists empty. apply mem_upair. now left.
  - rewrite (piV_false Hp). exists (graph (fun _ => empty) A).
    apply graph_mem_piSet. intros x Hx. apply mem_upair. now left.
Qed.

Lemma probe_unit_domain (A : V) (B : V -> V) :
  observe_product A B = unitSet -> A = empty.
Proof.
  intro H. apply ext. intros z. split; intro Hz; exfalso.
  - assert (Hp : pt ∈ˢ observe_product A B) by (rewrite H; exact pt_mem_unitSet).
    unfold observe_product in Hp.
    destruct (classic_em (isPropFibres A (fun x => upair empty (B x)))) as [Hf | Hf].
    + apply pt_ne_empty. symmetry.
      apply (eq_pt_of_mem_univ_zero (Hf z Hz)). apply mem_upair. now left.
    + rewrite (piV_false Hf) in Hp. exact (ne_pt_of_mem_piSet Hp eq_refl).
  - exact (not_mem_empty Hz).
Qed.

Theorem probe_exact (A A' : V) (B B' : V -> V) :
  observe_product A B = observe_product A' B' <->
  A = A' /\ forall x, x ∈ˢ A -> B x = B' x.
Proof.
  split.
  - intro He. unfold observe_product in He.
    destruct (proj1 (product_kernel _ _ _ _) He)
      as [[HA HB] | [[H0 _] | [H1 H1']]].
    + split; [exact HA |]. intros x Hx. apply probe_pair_injective. exact (HB x Hx).
    + destruct (probe_occupied A B) as [f Hf].
      unfold observe_product in Hf. rewrite H0 in Hf. exfalso. exact (not_mem_empty Hf).
    + pose proof (probe_unit_domain A B H1) as HA.
      pose proof (probe_unit_domain A' B' H1') as HA'. subst A A'.
      split; [reflexivity |]. intros x Hx. exfalso. exact (not_mem_empty Hx).
  - intros [HA HB]. subst A'. unfold observe_product. apply piV_congr.
    intros x Hx. now rewrite (HB x Hx).
Qed.

Theorem probe_refines_product (A A' : V) (B B' : V -> V) :
  observe_product A B = observe_product A' B' -> piV A B = piV A' B'.
Proof.
  intro H. apply product_kernel. left. now apply probe_exact.
Qed.

Theorem probe_separates_domains (n m : nat) : n <> m ->
    piV (typeU n) (fun _ => empty) = piV (typeU m) (fun _ => empty) /\
    observe_product (typeU n) (fun _ => empty) <> observe_product (typeU m) (fun _ => empty).
Proof.
  intro H. destruct (domain_loss H) as [Hne He].
  split; [exact He |]. intro Hp. apply Hne. apply probe_exact in Hp. exact (proj1 Hp).
Qed.
End Probe.

Print Assumptions probe_exact.
Print Assumptions probe_refines_product.
Print Assumptions probe_separates_domains.

Section Irrecoverable.
Context {V : Type} `{ST : SetTheory V}.

Theorem no_probe_decoder :
  ~ exists recover : V -> V, forall A B, recover (piV A B) = observe_product A B.
Proof.
  intros [recover H].
  destruct (probe_separates_domains (n := 0) (m := 1) ltac:(discriminate)) as [He Hne].
  apply Hne. rewrite <- (H (typeU 0) (fun _ => empty)),
                     <- (H (typeU 1) (fun _ => empty)).
  now rewrite He.
Qed.

End Irrecoverable.

Print Assumptions no_probe_decoder.
