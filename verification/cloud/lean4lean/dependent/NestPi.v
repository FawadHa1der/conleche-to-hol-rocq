(** Pointed function spaces whose sections respect a relation on
    arguments. An arbitrary subset of a strict set need not be strict
    in this interface. Here graph-not-mem-pt and the canonical section
    exclude coincidence of the restricted product with pt. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From ConLeche Require Import SetTheory.
From Joint Require Import EquationsCodes ProductBoundary.
Set Implicit Arguments.

Section Respect.
Context {V : Type} `{ST : SetTheory V}.

Definition resp (R : V -> V -> Prop) (X f : V) :=
  forall x y, x ∈ˢ X -> y ∈ˢ X -> R x y -> app f x = app f y.

Definition respPi (X : V) (R : V -> V -> Prop) (B : V -> V) :=
  pointCode empty (sep (piV X (fun x => decode (B x))) (resp R X))
                  (lamV X (fun x => chosen (B x))).

Lemma respPi_prop {X : V} {R : V -> V -> Prop} {B : V -> V} :
  (forall x, x ∈ˢ X -> decode (B x) ∈ˢ univ 0) ->
  decode (respPi X R B) ∈ˢ univ 0.
Proof.
  intro h. unfold respPi. rewrite decode_code. apply sep_mem_univ.
  rewrite (@piV_true V ST X (fun x => decode (B x)) h).
  apply truthVal_mem_univ_zero.
Qed.

Lemma respPi_congr {X : V} {R S : V -> V -> Prop} {B C : V -> V} :
  (forall x y, R x y <-> S x y) ->
  (forall x, x ∈ˢ X -> B x = C x) ->
  respPi X R B = respPi X S C.
Proof.
  intros h e. unfold respPi. f_equal.
  - assert (piV X (fun x => decode (B x)) = piV X (fun x => decode (C x))) as he.
    { apply piV_congr. intros x hx. now rewrite (e _ hx). }
    rewrite he. apply ext. intro f. rewrite !mem_sep. split; intros [hf hr]; split;
      [exact hf| |exact hf|]; intros x y hx hy hxy.
    + exact (hr _ _ hx hy (proj2 (h x y) hxy)).
    + exact (hr _ _ hx hy (proj1 (h x y) hxy)).
  - apply lamV_congr. intros x hx. now rewrite (e _ hx).
Qed.

Theorem respPi_in {X : V} {R : V -> V -> Prop} {B : V -> V} {n : nat} :
  X ∈ˢ univ (S (S (S n))) ->
  (forall x, x ∈ˢ X -> B x ∈ˢ pointedUniverse (S (S n))) ->
  (forall x y, x ∈ˢ X -> y ∈ˢ X -> R x y -> B x = B y) ->
  respPi X R B ∈ˢ pointedUniverse (S (S n)).
Proof.
  intros hx hb he.
  assert (ht : forall x, x ∈ˢ X -> decode (B x) ∈ˢ typeU (S (S (S n)))).
  { intros x h. exact (proj1 (in_pointed (hb x h))). }
  assert (hp : forall x, x ∈ˢ X -> chosen (B x) ∈ˢ decode (B x)).
  { intros x h. exact (proj1 (proj2 (in_pointed (hb x h)))). }
  assert (hsection : lamV X (fun x => chosen (B x)) ∈ˢ
    sep (piV X (fun x => decode (B x))) (resp R X)).
  { apply mem_sep. split.
    - apply lamV_mem; [exact hp|]. intros x h. exact (IsTy_of_mem_typeU (ht x h)).
    - intros x y h k rel. rewrite (app_lamV _ h), (app_lamV _ k), (he x y h k rel).
      reflexivity. }
  unfold respPi. apply code_in.
  - apply empty_mem_univ.
  - apply sep_mem_univ.
    destruct (classic_em (isPropFibres X (fun x => decode (B x)))) as [h|h].
    + rewrite (piV_true h). apply (univ_mono (m := 0)); [lia |apply truthVal_mem_univ_zero].
    + rewrite (piV_false h). apply piSet_mem_univ; [lia|exact hx|].
      intros x h'. exact (mem_univ_of_mem_typeU (ht x h')).
  - destruct (classic_em (isPropFibres X (fun x => decode (B x)))) as [h|h].
    + left. apply sep_mem_univ. rewrite (piV_true h). apply truthVal_mem_univ_zero.
    + right. split.
      * intro e. rewrite e in hsection.
        destruct (classic_em (isPtBody X (fun x => chosen (B x)))) as [hc|hc].
        -- rewrite (lamV_true hc) in hsection. exact (irreflexive_mem _ hsection).
        -- rewrite (lamV_false hc) in hsection. exact (graph_not_mem_pt hsection).
      * intro bad. apply mem_sep in bad. rewrite (piV_false h) in bad.
        exact (ne_pt_of_mem_piSet (proj1 bad) eq_refl).
  - exact hsection.
  - discriminate.
Qed.

End Respect.

Print Assumptions respPi_prop.
Print Assumptions respPi_congr.
Print Assumptions respPi_in.
