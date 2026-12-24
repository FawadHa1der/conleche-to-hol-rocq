(** The counting identity can be made intrinsic to bounded valuations,
    independently of the search algorithm. Add one tautology per
    variable. This changes no assignments, but excludes valuations
    where both slots of a pair are zero. Every crossing of cut one in
    the entire bounded grid is then a unique Boolean code. *)
From Stdlib Require Import List Arith Lia Bool Sorting.Permutation.
From LeanPort Require Import SemanticModel.
From Joint Require Import LimitDecl SharedLevel SharedCNF SharedSAT AffineGuard
  AffineBox AffineSharp AffineReduction AffineCount.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma grid_unique d b : NoDup (grid d b).
Proof.
  induction d as [|d ih]; [repeat constructor;cbn;auto|]. cbn [grid].
  pose proof (seq_NoDup (S b) 0) as nd. induction nd as [|x xs n _ step]; [constructor|].
  cbn [flat_map]. apply NoDup_app.
  - apply injective_map; [exact ih|congruence].
  - exact step.
  - intros y m t. apply in_map_iff in m. destruct m as [ys [<- _]].
    apply in_flat_map in t. destruct t as [a [p q]].
    apply in_map_iff in q. destruct q as [zs [e _]]. injection e as -> _. contradiction.
Qed.

Lemma grid_exact d b xs :
  In xs (grid d b) <-> length xs = d /\ Forall (fun x => x <= b) xs.
Proof.
  split.
  - revert xs. induction d as [|d ih];intros xs m.
    + destruct m as [<-|[]]. now split;constructor.
    + apply in_flat_map in m. destruct m as [a [p q]]. apply in_seq in p.
      apply in_map_iff in q. destruct q as [zs [<- g]]. destruct (ih _ g) as [l c].
      split; [cbn;lia|constructor;auto;lia].
  - intros [l c]. destruct (on_grid d c) as [ys [m e]].
    assert (len : length ys = d).
    { clear e l. revert ys m. induction d as [|d ih];intros ys m.
      - destruct m as [<-|[]]. reflexivity.
      - apply in_flat_map in m. destruct m as [a [_ q]].
        apply in_map_iff in q. destruct q as [zs [<- h]]. cbn. now rewrite (ih _ h). }
    assert (eq : ys = xs) by (apply (nth_ext _ _ 0 0); [lia|intros;apply e;lia]).
    now subst ys.
Qed.

Definition tautology i : clause := [(i,true);(i,false)].
Fixpoint pad d f :=
  match d with 0 => f | S i => tautology i :: pad i f end.

Lemma pad_member d f c :
  In c (pad d f) <-> (exists i, i < d /\ c = tautology i) \/ In c f.
Proof.
  induction d as [|d ih].
  - cbn. split;[auto|intros [[i [h _]]|m];[lia|exact m]].
  - cbn [In pad]. rewrite ih. split.
    + intros [e|[[i [h e]]|m]].
      * left. exists d;split; [lia|congruence].
      * left. exists i;split; [lia|exact e].
      * right;exact m.
    + intros [[i [h e]]|m]; [|auto].
      destruct (Nat.eq_dec i d); [left;congruence|right;left;exists i;split; [lia|exact e]].
Qed.

Lemma pad_scoped d f : scoped d f -> scoped d (pad d f).
Proof.
  intros sc c m. apply pad_member in m. destruct m as [[i [h ->]]|m]; [|exact (sc c m)].
  intros l [<-|[<-|[]]];exact h.
Qed.

Lemma pad_sat d f bs : sat (pad d f) bs = sat f bs.
Proof.
  induction d as [|d ih]; [reflexivity|]. unfold sat in *.
  cbn [pad tautology forallb existsb fst snd]. rewrite ih. now destruct (assign bs d).
Qed.

Lemma pad_size d f :
  nodes (wall d) + nodes (output (pad d f)) =
  5 + 13*d + 2 * (length f + length (concat f)).
Proof.
  destruct (cost d (pad d f)) as [n _]. rewrite n. clear n.
  induction d as [|d ih]; [cbn;lia|]. cbn [pad tautology length concat app]. lia.
Qed.

Lemma gates_le_signal d f xs : scoped d f ->
  vlevel_eval xs (gates f) <= Nat.max (vlevel_eval xs (input d)) (nth 0 xs 0).
Proof.
  induction f as [|c cs ih]; intro sc; [apply Nat.le_max_r|].
  specialize (ih (fun k m => sc k (or_intror m))).
  pose proof (disj_le xs (sc c (or_introl eq_refl))) as bound.
  cbn [gates vlevel_eval]. unfold vlevel_imax_nat.
  destruct (vlevel_eval xs (disj c));lia.
Qed.

Lemma pair_on d f xs : scoped d f ->
  vlevel_eval xs (input d) < vlevel_eval xs (gates (pad d f)) ->
  forall i, i < d -> 0 < vlevel_eval xs (pos i) \/ 0 < vlevel_eval xs (neg i).
Proof.
  intros sc h i lt. destruct (gates_high (pad_scoped sc) h) as [_ g].
  assert (m : In (tautology i) (pad d f)) by (apply pad_member;left;now exists i).
  specialize (g _ m). cbn [tautology disj wire fst snd vlevel_eval] in g. lia.
Qed.

Lemma canonical d f xs : scoped d f -> In xs (grid (arity d) 2) ->
  crosses_one d (pad d f) xs = true -> xs = encode d (decode xs) 2.
Proof.
  intros sc mem h. apply grid_exact in mem as [len bound].
  unfold crosses_one in h. apply AffineSearch.test_exact in h.
  destruct h as [lo hi]. unfold output in hi. cbn [vlevel_eval] in hi.
  pose proof (dormant lo) as cheap. apply by_pairs; [exact len| |].
  - pose proof (gates_le_signal xs (pad_scoped sc)).
    apply Forall_forall with (x:=nth 0 xs 0) in bound.
    + lia.
    + apply nth_In. rewrite len. unfold arity;lia.
  - intros i lt. pose proof (exclusive_slots lo lt) as low. cbv zeta in low.
    pose proof (@pair_on d f xs sc ltac:(lia) i lt).
    unfold decode. destruct (vlevel_eval xs (pos i));cbn [negb bit Nat.ltb Nat.leb];lia.
Qed.

Definition grid_solutions d f :=
  filter (crosses_one d (pad d f)) (grid (arity d) 2).

Theorem grid_table d f : scoped d f ->
  Permutation (grid_solutions d f) (filter (crosses_one d (pad d f)) (table d)).
Proof.
  intro sc. apply NoDup_Permutation.
  - apply NoDup_filter,grid_unique.
  - apply NoDup_filter. exact (Permutation_NoDup (cube_permutation d) (distinct d)).
  - intro xs. unfold grid_solutions. rewrite !filter_In. split.
    + intros [m h]. split;[rewrite (canonical sc m h);apply represented|exact h].
    + intros [m h]. split; [apply grid_exact;exact (candidate_bound m)|exact h].
Qed.

Theorem grid_permutation d f : scoped d f ->
  Permutation (grid_solutions d f) (map (code d) (filter (sat f) (cube d))).
Proof.
  intro sc. eapply Permutation_trans; [exact (grid_table sc)|].
  pose proof (parsimonious (pad_scoped sc)) as p.
  assert (eq : filter (sat (pad d f)) (cube d) = filter (sat f) (cube d)).
  { clear p. induction (cube d) as [|b bs ih]; [reflexivity|].
    cbn [filter]. now rewrite pad_sat,ih. }
  now rewrite eq in p.
Qed.

Corollary grid_count d f : scoped d f ->
  length (grid_solutions d f) = length (filter (sat f) (cube d)).
Proof. intro sc. rewrite (Permutation_length (grid_permutation sc)),length_map. reflexivity. Qed.

Print Assumptions grid_unique.
Print Assumptions grid_exact.
Print Assumptions pad_member.
Print Assumptions pad_scoped.
Print Assumptions pad_sat.
Print Assumptions pad_size.
Print Assumptions gates_le_signal.
Print Assumptions pair_on.
Print Assumptions canonical.
Print Assumptions grid_table.
Print Assumptions grid_permutation.
Print Assumptions grid_count.
