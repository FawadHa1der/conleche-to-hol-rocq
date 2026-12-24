(** A finite table of intervals, reusable at every cut. The height
    of syntax affects the values but not the number of rows. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel LevelPeak.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import LevelAxis LevelRays.

Definition probes U ys h :=
  map (fun i => set_at i h ys)
    (filter (fun i => 0 <? atn ys i) (seq 0 U)).

Lemma detect U ys h (test:list nat -> bool) :
  existsb test (probes U ys h) = true <-> ray U ys h (fun zs => test zs = true).
Proof.
  unfold probes,ray. rewrite existsb_exists. split.
  - intros [xs [mem a]]. apply in_map_iff in mem as [i [<- f]].
    apply filter_In in f as [k pos]. apply in_seq in k. apply Nat.ltb_lt in pos.
    exists i. split;[lia|auto].
  - intros (i & k & pos & a). exists (set_at i h ys). split;[|exact a].
    apply in_map_iff. exists i. split;[reflexivity|]. apply filter_In. rewrite in_seq,Nat.ltb_lt. lia.
Qed.

Record band := interval { bottom:nat; top:nat; continues:bool; escapes:bool }.
Definition line U u v ys :=
  let h := height u v in
  let pairs := map (fun xs => (vlevel_eval xs u, vlevel_eval xs v)) (probes U ys h) in
  interval (vlevel_eval ys u) (vlevel_eval ys v)
    (existsb (fun p => (h <=? snd p) && (fst p <? snd p)) pairs)
    (existsb (fun p => (fst p <? h) && (h <=? snd p)) pairs).
Definition table U u v := map (line U u v) (grid U 1).
Definition covers b s := (bottom s <=? b) && ((b <? top s) || continues s).
Definition hits b := existsb (covers b).
Definition unbounded := existsb escapes.

Lemma any_map {A B:Type} (f:A -> B) test xs :
  existsb test (map f xs) = existsb (fun x => test (f x)) xs.
Proof. induction xs;cbn;congruence. Qed.

Lemma through U ys u v :
  continues (line U u v ys) = true <-> growing U ys u v.
Proof.
  unfold line. cbn [continues]. rewrite any_map,detect. unfold growing,ray.
  setoid_rewrite andb_true_iff. setoid_rewrite Nat.leb_le.
  reflexivity.
Qed.

Lemma tail U ys u v :
  escapes (line U u v ys) = true <-> free U ys u v.
Proof.
  unfold line. cbn [escapes]. rewrite any_map,detect. unfold free,ray.
  setoid_rewrite andb_true_iff. setoid_rewrite Nat.leb_le.
  reflexivity.
Qed.

Section Row.
Context {U:nat} {u v:VLevel} (wu:vlevel_wf U u) (wv:vlevel_wf U v).

Lemma cover ys b : bits U ys ->
  (covers b (line U u v ys) = true <-> exists xs, mask U xs ys /\ leap u v b xs).
Proof.
  intro small. unfold covers. rewrite andb_true_iff,orb_true_iff,through,Nat.ltb_lt,Nat.leb_le.
  symmetry. exact (cross wu wv b small).
Qed.

Theorem crossing b : hits b (table U u v) = true <-> exists xs, leap u v b xs.
Proof.
  unfold hits,table. rewrite any_map,existsb_exists. split.
  - intros [ys [small test]]. destruct (proj1 (cover b small) test) as (xs & _ & ok).
    now exists xs.
  - intros [xs ok]. destruct (least U xs) as [ys [small same]]. exists ys.
    split;[assumption|]. apply (cover b small). now exists xs.
Qed.

Theorem escape_test : unbounded (table U u v) = true <-> exists xs, gap u v xs.
Proof.
  unfold unbounded,table. rewrite any_map,existsb_exists. split.
  - intros [ys [small test]]. apply tail in test.
    destruct (proj2 (escape wu wv small) test) as (xs & _ & ok). now exists xs.
  - intros [xs ok]. destruct (least U xs) as [ys [small same]]. exists ys.
    split;[assumption|]. apply tail. apply (escape wu wv small). now exists xs.
Qed.
End Row.

Lemma length_grid U : length (grid U 1) = 2^U.
Proof.
  induction U;[reflexivity|]. cbn [grid seq flat_map].
  rewrite !length_app,!length_map,IHU,Nat.pow_succ_r'. cbn [length]. lia.
Qed.

Lemma size U u v :
  length (table U u v) = 2^U /\
  forall ys, length (probes U ys (height u v)) <= U.
Proof.
  split;[unfold table;rewrite length_map;apply length_grid|].
  intro ys. unfold probes. rewrite length_map. pose proof (filter_length (fun i => 0 <? atn ys i) (seq 0 U)) as p.
  rewrite length_seq in p. lia.
Qed.

Print Assumptions detect.
Print Assumptions any_map.
Print Assumptions through.
Print Assumptions tail.
Print Assumptions cover.
Print Assumptions crossing.
Print Assumptions escape_test.
Print Assumptions length_grid.
Print Assumptions size.
