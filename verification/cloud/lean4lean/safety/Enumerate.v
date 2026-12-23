(** Exact-size enumeration of de Bruijn syntax. Variables cost one node
    regardless of the index. An application chooses the size of its
    operator first, so different splits never enumerate the same term. *)
From Stdlib Require Import List Arith Lia.
From Joint Require Import Arrows.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation term := (tm unit).

Fixpoint nodes (t:term) : nat :=
  match t with
  | var _ => 1
  | lam _ b => S (nodes b)
  | app f x => S (nodes f + nodes x)
  end.

Lemma nodes_positive t : 0 < nodes t.
Proof. destruct t; cbn; lia. Qed.

Module ExactSize.
Definition pairs (fs xs:list term) := flat_map (fun f => map (app f) xs) fs.

(** Structural fuel bounds recursive calls by the original size. A
    positive split i + j = S m has 1 <= i <= m and j = S m - i. *)
Fixpoint pool (fuel n k:nat) {struct fuel} : list term :=
  match fuel, n with
  | 0, _ | _, 0 => []
  | S _, 1 => map var (seq 0 k)
  | S r, S (S m) =>
      map (lam tt) (pool r (S m) (S k)) ++
      flat_map (fun i => pairs (pool r i k) (pool r (S m - i) k)) (seq 1 m)
  end.

Lemma in_pairs fs xs t :
  In t (pairs fs xs) <->
  exists f x, In f fs /\ In x xs /\ app f x = t.
Proof.
  unfold pairs. rewrite in_flat_map. split.
  - intros [f [a b]]. apply in_map_iff in b as [x [e c]]. now exists f,x.
  - intros [f [x [a [b <-]]]]. exists f. split; [exact a|now apply in_map].
Qed.

Theorem pool_spec fuel : forall n k t, n <= fuel ->
  (In t (pool fuel n k) <-> scoped k t /\ nodes t = n).
Proof.
  induction fuel as [|r ih]; intros [|[|m]] k t h; try lia;
    cbn [pool]; try (pose proof (nodes_positive t); cbn; intuition lia).
  - rewrite in_map_iff. split.
    + intros [i [<- hit]]. apply in_seq in hit. cbn. split; [lia|reflexivity].
    + destruct t as [i|[] b|f x]; cbn [scoped nodes].
      * intros [hi _]. exists i. rewrite in_seq. split; [reflexivity|lia].
      * pose proof (nodes_positive b). lia.
      * pose proof (nodes_positive f). lia.
  - rewrite in_app_iff, in_map_iff, in_flat_map. split.
    + intros [[b [<- hb]]|[i [hi hfx]]].
      * apply (ih (S m) (S k) b ltac:(lia)) in hb. cbn. intuition congruence.
      * apply in_seq in hi. apply in_pairs in hfx as [f [x [hf [hx <-]]]].
        apply (ih i k f ltac:(lia)) in hf.
        apply (ih (S m - i) k x ltac:(lia)) in hx.
        cbn [scoped nodes]. intuition lia.
    + destruct t as [i|[] b|f x]; cbn [scoped nodes]; intros [s sz].
      * discriminate.
      * left. exists b. rewrite (ih (S m) (S k) b ltac:(lia)). intuition lia.
      * right. exists (nodes f). pose proof (nodes_positive f). pose proof (nodes_positive x).
        split; [rewrite in_seq; lia|]. apply in_pairs. exists f,x.
        rewrite (ih (nodes f) k f ltac:(lia)), (ih (S m - nodes f) k x ltac:(lia)).
        intuition lia.
Qed.

Lemma nodup_map {A B} (f:A -> B) xs :
  (forall x y, f x = f y -> x = y) ->
  NoDup xs -> NoDup (map f xs).
Proof.
  intros inj h. induction h; cbn; constructor; [|assumption].
  intro e. apply in_map_iff in e as [y [eq hit]]. apply inj in eq. now subst.
Qed.

Lemma nodup_flat {A B} (f:A -> list B) xs :
  NoDup xs ->
  (forall i, In i xs -> NoDup (f i)) ->
  (forall i j t, In i xs -> In j xs -> In t (f i) -> In t (f j) -> i = j) ->
  NoDup (flat_map f xs).
Proof.
  induction 1 as [|i xs absent _ ih]; intros each apart; [constructor|].
  cbn [flat_map]. apply NoDup_app.
  - apply each. now left.
  - apply ih.
    + intros j hj. apply each. now right.
    + intros j k t hj hk. apply apart; now right.
  - intros t it e. apply in_flat_map in e as [j [hj jt]].
    apply absent. rewrite (apart i j t (or_introl eq_refl) (or_intror hj) it jt). exact hj.
Qed.

Lemma nodup_pairs fs xs : NoDup fs -> NoDup xs -> NoDup (pairs fs xs).
Proof.
  intros hf hx. apply nodup_flat; [exact hf| |].
  - intros f _. apply nodup_map; [congruence|exact hx].
  - intros f g t _ _ a b. apply in_map_iff in a as [x [<- _]].
    apply in_map_iff in b as [y [e _]]. congruence.
Qed.

Theorem pool_nodup fuel : forall n k, n <= fuel -> NoDup (pool fuel n k).
Proof.
  induction fuel as [|r ih]; intros [|[|m]] k h; try lia;
    cbn [pool]; try solve [constructor].
  - apply nodup_map; [congruence|apply seq_NoDup].
  - apply NoDup_app.
    + apply nodup_map; [congruence|apply ih; lia].
    + apply nodup_flat; [apply seq_NoDup| |].
      * intros i hi. apply in_seq in hi. apply nodup_pairs; apply ih; lia.
      * intros i j t hi hj a b. apply in_seq in hi. apply in_seq in hj.
        apply in_pairs in a as [f [x [hf [_ <-]]]].
        apply in_pairs in b as [g [y [hg [_ e]]]].
        apply (@pool_spec r i k f ltac:(lia)) in hf.
        apply (@pool_spec r j k g ltac:(lia)) in hg.
        destruct hf, hg. congruence.
    + intros t a b. apply in_map_iff in a as [body [<- _]].
      apply in_flat_map in b as [i [_ b]].
      apply in_pairs in b as [f [x [_ [_ e]]]]. discriminate.
Qed.

End ExactSize.
Definition terms n k := ExactSize.pool n n k.

Theorem terms_spec n k t : In t (terms n k) <-> Arrows.scoped k t /\ nodes t = n.
Proof. apply ExactSize.pool_spec. lia. Qed.

Theorem terms_nodup n k : NoDup (terms n k).
Proof. apply ExactSize.pool_nodup. lia. Qed.

Print Assumptions terms_spec.
Print Assumptions terms_nodup.
