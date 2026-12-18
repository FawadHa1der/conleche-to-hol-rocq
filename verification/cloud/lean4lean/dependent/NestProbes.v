(** Optimal number of open valuations for the paired observer.
    The count is per choice of the universe parameters. It concerns
    free variables, not the number of bound-variable assignments
    implicit in equality of two function spaces. *)
From Stdlib Require Import List Arith PeanoNat Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping.
From ConLeche Require Import SetTheory.
From Joint Require Import Nest NestModel.
Import ListNotations.
Unset Implicit Arguments.

Definition width (k : nat) := S (Nat.log2 (k - 1)).

Theorem width_spec k m :
  width k <= m <-> 0 < m /\ k <= 2 ^ m.
Proof.
  unfold width. destruct k as [|[|k]].
  - cbn. lia.
  - cbn. pose proof (Nat.pow_nonzero 2 m ltac:(lia)). lia.
  - pose proof (Nat.log2_spec (S (S k) - 1) ltac:(lia)) as [lo hi].
    split.
    + intro h. split; [lia|].
      pose proof (Nat.pow_le_mono_r 2 (S (Nat.log2 (S (S k) - 1))) m
           ltac:(lia) h). lia.
    + intros [_ h]. destruct (le_lt_dec (S (Nat.log2 (S (S k) - 1))) m);
        [assumption|].
      pose proof (Nat.pow_le_mono_r 2 m (Nat.log2 (S (S k) - 1))
           ltac:(lia) ltac:(lia)). lia.
Qed.

Section Probes.
Context {V : Type} `{ST : SetTheory V}.

Definition bit (p i : nat) : V :=
  if Nat.testbit i p then unitSet else empty.

Lemma bit_valid p i : bit p i ∈ˢ typeU 0.
Proof.
  unfold bit. destruct (Nat.testbit i p);
    [exact unitSet_mem_univ_zero|apply empty_mem_typeU].
Qed.

Definition tests (k : nat) := map bit (seq 0 (width k)).

Theorem tests_size k : length (tests k) = width k.
Proof. unfold tests. now rewrite length_map, length_seq. Qed.

Theorem tests_separate k :
  Separates k (fun r => In r (tests k)).
Proof.
  unfold tests. constructor.
  - exists (bit 0). apply in_map. apply in_seq. unfold width. lia.
  - intros r h i _. apply in_map_iff in h. destruct h as [p [<- _]]. apply bit_valid.
  - intros i j hi hj he. apply Nat.bits_inj. intro p.
    destruct (lt_dec p (width k)) as [hp|hp].
    + assert (h : In (bit p) (map bit (seq 0 (width k)))) by (apply in_map; apply in_seq; lia).
      specialize (he (bit p) h).
      unfold bit in he. destruct (Nat.testbit i p), (Nat.testbit j p);
        try reflexivity; exfalso; apply unitSet_ne_empty; congruence.
    + pose proof (proj1 (width_spec k (width k)) (Nat.le_refl _)) as [_ hm].
      rewrite <- (Nat.mod_small i (2 ^ width k) ltac:(lia)).
      rewrite <- (Nat.mod_small j (2 ^ width k) ltac:(lia)).
      now rewrite !Nat.mod_pow2_bits_high by lia.
Qed.

Theorem logarithmic_exact k t s :
  scope k t -> scope k s ->
  ((forall ls p, p < width k -> den ls (bit p) t = den ls (bit p) s)
     <-> Match t s).
Proof.
  intros ht hs.
  rewrite <- (den_exact _ _ _ _ (tests_separate k) ht hs).
  split.
  - intros he ls r h. unfold tests in h. apply in_map_iff in h.
    destruct h as [p [<- hp]]. apply in_seq in hp. apply he. lia.
  - intros he ls p hp. apply he. unfold tests. apply in_map. apply in_seq. lia.
Qed.

(** Necessity uses only the atomic terms. A collision between two columns
    makes the corresponding variables indistinguishable. *)
Lemma separating_necessary k R :
  (forall r, R r -> forall i, i < k -> r i ∈ˢ typeU 0) ->
  (forall t s, scope k t -> scope k s ->
      (forall ls rho, R rho -> den ls rho t = den ls rho s) -> Match t s) ->
  Separates k R.
Proof.
  intros valid reflect. constructor.
  - destruct (classic_em (exists rho, R rho)); [assumption|].
    exfalso. apply (reflect (NSort VLZero) (NPi (NSort VLZero) (NSort VLZero))
                    I (conj I I)).
    intros ls rho h. exfalso. eauto.
  - exact valid.
  - intros i j hi hj he. apply (reflect (NVar i) (NVar j) hi hj).
    intros ls rho h. cbn [den]. now rewrite (he rho h).
Qed.

Local Fixpoint columns (m : nat) : list (list V) :=
  match m with
  | 0 => [[]]
  | S n => map (cons empty) (columns n) ++ map (cons unitSet) (columns n)
  end.

Local Lemma count_columns m : length (columns m) = 2 ^ m.
Proof.
  induction m as [|n ih]; [reflexivity |].
  cbn [columns]. rewrite length_app, !length_map, ih. cbn. lia.
Qed.

Local Definition column (rows : list (nat -> V)) (i : nat) :=
  map (fun r => r i) rows.

Local Lemma column_possible rows i :
  (forall r, In r rows -> r i ∈ˢ typeU 0) ->
  In (column rows i) (columns (length rows)).
Proof.
  induction rows as [|r rows ih]; intro h; [left; reflexivity|].
  specialize (ih (fun s hs => h s (or_intror hs))).
  specialize (h r (or_introl eq_refl)).
  cbn [length columns column map]. apply in_or_app.
  destruct (classic_em (exists x, x ∈ˢ r i)) as [[x hx]|hx].
  - right. rewrite (eq_unitSet_of_mem_univ_zero h hx). now apply in_map.
  - assert (he : r i = empty).
    { apply ext. intro x. split; intro hv; exfalso.
      - apply hx. now exists x.
      - exact (not_mem_empty hv). }
    left. rewrite he. now apply in_map.
Qed.

Local Lemma column_entry rows i j :
  column rows i = column rows j -> forall r, In r rows -> r i = r j.
Proof.
  induction rows as [|r rows ih]; intros he s hs; [contradiction|].
  cbn [column map] in he. injection he as h h'.
  destruct hs as [<-|hs]; [exact h|]. exact (ih h' s hs).
Qed.

Local Lemma columns_distinct k rows :
  Separates k (fun r => In r rows) ->
  forall indices, NoDup indices -> (forall i, In i indices -> i < k) ->
    NoDup (map (column rows) indices).
Proof.
  intros sep indices h. induction h as [|i is hni _ ih]; intro hlt; constructor.
  - intro hm. apply in_map_iff in hm. destruct hm as [j [he hj]].
    assert (j = i).
    { apply (test_injective _ _ sep);
        [apply hlt; now right|apply hlt; now left|now apply column_entry]. }
    subst. contradiction.
  - apply ih. intros j hj. apply hlt. now right.
Qed.

Theorem tests_optimal k rows :
  Separates k (fun r => In r rows) -> width k <= length rows.
Proof.
  intro sep. apply width_spec. split.
  - destruct (test_exists _ _ sep) as [r hr]. destruct rows; [contradiction|cbn; lia].
  - rewrite <- count_columns.
    replace k with (length (map (column rows) (seq 0 k))) at 1
      by now rewrite length_map, length_seq.
    apply NoDup_incl_length.
    + apply (columns_distinct k rows sep); [apply seq_NoDup |].
      intros i hi. apply in_seq in hi. lia.
    + intros c hc. apply in_map_iff in hc. destruct hc as [i [<- hi]].
      apply in_seq in hi. apply column_possible. intros r hr.
      exact (test_valid _ _ sep r hr i ltac:(lia)).
Qed.

End Probes.

Print Assumptions logarithmic_exact.
Print Assumptions separating_necessary.
Print Assumptions tests_optimal.
