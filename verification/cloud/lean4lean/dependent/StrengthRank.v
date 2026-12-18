(** A rank-reflecting version of the pointed semantics.

    Codes are wrapped in a graph on a fixed inhabited domain [badge].
    The distinguished slot in [badge] is itself a graph on an *empty*
    domain, so it is not a possible value of any well-typed variable.
    Consequently a function graph cannot double as a code. This permits
    an intrinsic rank on arbitrary term values, including functions.
    No assumption about the ambient implementation of graph is needed
    beyond the ConLeche.SetTheory interface. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory.
From Joint Require Import ProductBoundary EquationsCodes.
Set Implicit Arguments.
Unset Strict Implicit.

Section Rank.
Context {V : Type} `{ST : SetTheory V}.

Definition badge := piSet empty (fun _ => univ 0).
Definition slot := graph (fun _ => pt) empty.

Lemma slot_mem : slot ∈ˢ badge.
Proof. apply graph_mem_piSet. intros x hx. exfalso. exact (not_mem_empty hx). Qed.

Lemma badge_small : badge ∈ˢ univ 1.
Proof.
  apply piSet_mem_univ; [lia|apply empty_mem_univ|].
  intros x hx. exact (univ_mem_succ 0).
Qed.

Lemma rank_univ_lt n m : n < m -> univ n ∈ˢ univ m.
Proof. intro h. apply (univ_mono h). apply univ_mem_succ. Qed.

Lemma rank_univ_inj n m : univ n = univ m -> n = m.
Proof.
  intro h. destruct (Nat.lt_trichotomy n m) as [lt|[eq|gt]].
  - exfalso. apply (irreflexive_mem (univ m)).
    rewrite <- h at 1. exact (rank_univ_lt lt).
  - exact eq.
  - exfalso. apply (irreflexive_mem (univ n)).
    rewrite h at 1. exact (rank_univ_lt gt).
Qed.

Lemma no_empty_graph {A f B} :
  f ∈ˢ piSet A B -> (exists x, x ∈ˢ A) -> f <> slot.
Proof.
  intros hf [x hx] he. rewrite he in hf.
  pose proof (@graph_mem_piSet V ST empty (fun _ => pt) (fun _ => unitSet)
    (fun _ _ => pt_mem_unitSet)) as hs.
  rewrite (piSet_dom_unique hf hs) in hx. exact (not_mem_empty hx).
Qed.

Inductive shape : nat -> V -> Prop :=
| shape_proof : shape 0 pt
| shape_code : forall n c X,
    c ∈ˢ piSet badge X ->
    codeTag (app c slot) = univ n ->
    shape (S n) c
| shape_arrow : forall i j A B f,
    f ∈ˢ piSet A B ->
    (exists x, x ∈ˢ A) ->
    (forall x, x ∈ˢ A -> shape i x) ->
    (forall x, x ∈ˢ A -> shape (S j) (app f x)) ->
    shape (Nat.max i (S j)) f.

Lemma slot_unshaped n : ~ shape n slot.
Proof.
  intro h. remember slot as a eqn:e in h. destruct h.
  - exact (graph_ne_pt (eq_sym e)).
  - exact (no_empty_graph H (ex_intro _ slot slot_mem) e).
  - exact (no_empty_graph H H0 e).
Qed.

Lemma shapes_exclude_badge i A :
  (forall x, x ∈ˢ A -> shape i x) -> A <> badge.
Proof. intros h e. subst A. exact (slot_unshaped (h slot slot_mem)). Qed.

Theorem shape_unique i x :
  shape i x -> forall j, shape j x -> i = j.
Proof.
  intro h. induction h as [|n c X mem tag|i j A B f mem live dom idom cod icod];
    intros k h; inversion h as [|n' c' X' mem' tag'|i' j' A' B' f' mem' live' dom' cod']; subst.
  - reflexivity.
  - exfalso. exact (ne_pt_of_mem_piSet mem' eq_refl).
  - exfalso. exact (ne_pt_of_mem_piSet mem' eq_refl).
  - exfalso. exact (ne_pt_of_mem_piSet mem eq_refl).
  - f_equal. apply rank_univ_inj. now rewrite <- tag, <- tag'.
  - exfalso. exact (shapes_exclude_badge dom' (piSet_dom_unique mem' mem)).
  - exfalso. exact (ne_pt_of_mem_piSet mem eq_refl).
  - exfalso. exact (shapes_exclude_badge dom (piSet_dom_unique mem mem')).
  - pose proof (piSet_dom_unique mem mem') as he. subst A'.
    destruct live as [a ha]. f_equal.
    + exact (idom a ha _ (dom' a ha)).
    + exact (icod a ha _ (cod' a ha)).
Qed.

Definition raw_rank a := codeTag (app a slot).
Definition rank_decode a := decode (app a slot).
Definition rank_chosen a := chosen (app a slot).

Definition rank_universe n :=
  sep (piSet badge (fun _ => pointedUniverse n))
    (fun a => raw_rank a = univ n /\
      forall x, x ∈ˢ rank_decode a -> shape n x).

Lemma rank_of_code n a : a ∈ˢ rank_universe n -> raw_rank a = univ n.
Proof. unfold rank_universe. rewrite mem_sep. tauto. Qed.

Lemma rank_shape n a : a ∈ˢ rank_universe n ->
  forall x, x ∈ˢ rank_decode a -> shape n x.
Proof. unfold rank_universe. rewrite mem_sep. tauto. Qed.

Lemma rank_pointed n a : a ∈ˢ rank_universe n -> app a slot ∈ˢ pointedUniverse n.
Proof.
  unfold rank_universe. rewrite mem_sep. intros [h _].
  exact (app_mem_piSet h slot_mem).
Qed.

Lemma in_ranked n a : a ∈ˢ rank_universe n ->
  rank_decode a ∈ˢ typeU (S n) /\ rank_chosen a ∈ˢ rank_decode a /\
  (n = 0 -> rank_decode a ∈ˢ univ 0).
Proof. intro h. exact (in_pointed (rank_pointed h)). Qed.

Definition rank_code (r X p : V) := graph (fun _ => pointCode r X p) badge.

Lemma rank_code_decode r X p : rank_decode (rank_code r X p) = X.
Proof.
  unfold rank_decode, rank_code. rewrite (app_graph slot_mem). apply decode_code.
Qed.

Lemma rank_code_in n X p :
  X ∈ˢ univ (S n) -> IsTy X -> p ∈ˢ X ->
  (n = 0 -> X ∈ˢ univ 0) -> (forall x, x ∈ˢ X -> shape n x) ->
  rank_code (univ n) X p ∈ˢ rank_universe n.
Proof.
  intros hx ty live prop shapes. unfold rank_universe. apply mem_sep.
  split.
  - apply graph_mem_piSet. intros z hz.
    exact (code_in (univ_mem_succ n) hx ty live prop).
  - split.
    + unfold raw_rank, rank_code. rewrite (app_graph slot_mem). apply tag_code.
    + now rewrite rank_code_decode.
Qed.

Lemma rank_universe_small n : rank_universe n ∈ˢ univ (S (S n)).
Proof.
  apply sep_mem_univ. apply piSet_mem_univ; [lia| |].
  - apply (univ_mono (m := 1)); [lia|exact badge_small].
  - intros x hx. unfold pointedUniverse. apply sep_mem_univ.
    apply piSet_mem_univ; [lia| |].
    + apply (univ_mono (m := 2)); [lia|exact (univ_mem_succ 1)].
    + intros _ _. exact (univ_mem_succ (S n)).
Qed.

Lemma rank_universe_shape n a : a ∈ˢ rank_universe n -> shape (S n) a.
Proof.
  unfold rank_universe. rewrite mem_sep. intros [h [tag _]].
  exact (shape_code h tag).
Qed.

Lemma rank_universe_strict n : Strict (rank_universe n).
Proof.
  split.
  - intro E. destruct exists_mem_pt as [x hx]. rewrite <- E in hx.
    apply mem_sep in hx.
    apply (@graph_not_mem_pt V ST (fun z => app x z) badge).
    rewrite <- E. rewrite (graph_app_eq (proj1 hx)). now apply mem_sep.
  - intro h. apply mem_sep in h. exact (ne_pt_of_mem_piSet (proj1 h) eq_refl).
Qed.

Fixpoint rank_seed n : V :=
  match n with
  | 0 => rank_code (univ 0) unitSet pt
  | S k => rank_code (univ (S k)) (rank_universe k) (rank_seed k)
  end.

Lemma rank_seed_in n : rank_seed n ∈ˢ rank_universe n.
Proof.
  induction n as [|n ih].
  - apply rank_code_in.
    + apply (univ_mono (m := 0)); [lia|exact unitSet_mem_univ_zero].
    + left. exact unitSet_mem_univ_zero.
    + exact pt_mem_unitSet.
    + intros _. exact unitSet_mem_univ_zero.
    + intros x hx. rewrite (proj1 (mem_unitSet_iff x) hx). apply shape_proof.
  - apply rank_code_in.
    + apply rank_universe_small.
    + right. apply rank_universe_strict.
    + exact ih.
    + discriminate.
    + apply rank_universe_shape.
Qed.

Definition rank_sort n := rank_seed (S n).

Lemma rank_sort_in n : rank_sort n ∈ˢ rank_universe (S n).
Proof. apply rank_seed_in. Qed.

Lemma rank_sort_decode n : rank_decode (rank_sort n) = rank_universe n.
Proof. apply rank_code_decode. Qed.

(** The universe labels admit a direct implementation of impredicative
    maximum by membership tests. This avoids extracting nat witnesses
    from existential proofs. *)
Definition rank_imax (a b : V) :=
  iteV (b = univ 0) (univ 0) (iteV (a ∈ˢ b) b a).

Lemma rank_imax_correct i j :
  rank_imax (univ i) (univ j) = univ (imaxNat i j).
Proof.
  unfold rank_imax. destruct j as [|j].
  - rewrite (iteV_true _ _ eq_refl). reflexivity.
  - rewrite (iteV_false _ _ (fun h => Nat.neq_succ_0 j (rank_univ_inj h))).
    unfold imaxNat.
    destruct (Nat.lt_ge_cases i (S j)) as [lt|ge].
    + rewrite (iteV_true _ _ (rank_univ_lt lt)). now rewrite Nat.max_r by lia.
    + rewrite (iteV_false _ _); [now rewrite Nat.max_l by lia|].
      intro h. apply (irreflexive_mem (univ i)). exact (univ_mono ge h).
Qed.

(** Read the distinguished fibre from the graph. Even if a raw syntax
    expression is ill-typed, equality of graphs still implies equality
    of observations. This is the only property needed for substitution. *)
Definition rank_pi (a : V) (b : V -> V) :=
  rank_code (rank_imax (raw_rank a)
      (raw_rank (app (graph b (rank_decode a)) (rank_chosen a))))
    (piV (rank_decode a) (fun x => rank_decode (b x)))
    (lamV (rank_decode a) (fun x => rank_chosen (b x))).

Lemma rank_pi_congr {a : V} {b b' : V -> V} :
  (forall x, x ∈ˢ rank_decode a -> b x = b' x) -> rank_pi a b = rank_pi a b'.
Proof.
  intro h. unfold rank_pi. rewrite (graph_congr h). f_equal.
  - apply piV_congr. intros x hx. now rewrite (h x hx).
  - apply lamV_congr. intros x hx. now rewrite (h x hx).
Qed.

Lemma rank_pi_in {u v : nat} {a : V} {b : V -> V} :
  a ∈ˢ rank_universe u ->
  (forall x, x ∈ˢ rank_decode a -> b x ∈ˢ rank_universe v) ->
  rank_pi a b ∈ˢ rank_universe (imaxNat u v).
Proof.
  intros ha hb.
  destruct (in_ranked ha) as [ta [ax _]].
  assert (tb : forall x, x ∈ˢ rank_decode a -> rank_decode (b x) ∈ˢ typeU (S v)).
  { intros x hx. exact (proj1 (in_ranked (hb x hx))). }
  assert (prop : v = 0 -> piV (rank_decode a) (fun x => rank_decode (b x)) ∈ˢ univ 0).
  { intro hv.
    assert (fib : isPropFibres (rank_decode a) (fun x => rank_decode (b x))).
    { intros x hx. exact (proj2 (proj2 (in_ranked (hb x hx))) hv). }
    rewrite (piV_true fib). apply truthVal_mem_univ_zero. }
  unfold rank_pi. rewrite (app_graph ax), (rank_of_code ha),
    (rank_of_code (hb _ ax)), rank_imax_correct.
  apply rank_code_in.
  - destruct v as [|v].
    + apply (univ_mono (m := 0)); [lia|apply prop; reflexivity].
    + exact (mem_univ_of_mem_typeU (piV_mem_typeU ta tb)).
  - apply IsTy_piV.
  - apply lamV_mem.
    + intros x hx. exact (proj1 (proj2 (in_ranked (hb x hx)))).
    + intros x hx. exact (IsTy_of_mem_typeU (tb x hx)).
  - destruct v; [exact prop|]. unfold imaxNat. lia.
  - intros f hf. destruct v as [|v].
    + rewrite (eq_pt_of_mem_univ_zero (prop eq_refl) hf). exact shape_proof.
    + assert (hf' : f <> pt).
      { intro he.
        pose proof (rank_shape (hb _ ax) (app_mem_piV hf ax)) as h.
        rewrite he, app_pt in h. discriminate (shape_unique h shape_proof). }
      pose proof (mem_piSet_of_mem_piV hf hf') as mem.
      eapply shape_arrow.
      * exact mem.
      * exists (rank_chosen a). exact ax.
      * exact (rank_shape ha).
      * intros x hx. exact (rank_shape (hb _ hx) (app_mem_piSet mem hx)).
Qed.
End Rank.

Print Assumptions shape_unique.
Print Assumptions rank_seed_in.
Print Assumptions rank_imax_correct.
Print Assumptions rank_pi_in.
