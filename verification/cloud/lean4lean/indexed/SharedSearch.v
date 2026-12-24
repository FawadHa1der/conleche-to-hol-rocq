(** A finite procedure for simultaneous rank and motive instantiations.
    No search over VLevels, proof terms, environments or infinite orbits. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel.
From Joint Require Import MultiDecl FlexDecl SharedDecl SharedLevel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition scan (J:ranks) (K:width) (rs:list entry)
    (bound:VLevel -> VLevel -> nat) (test:VLevel -> nat -> nat -> bool) :=
  existsb (fun nv =>
    let u := J (fst nv) in let v := snd nv in
    existsb (fun xs => test v (vlevel_eval xs u) (vlevel_eval xs v))
            (grid (S (K (fst nv))) (bound u v))) rs.

Definition witness (J:ranks) (rs:list entry) (p:VLevel -> VLevel -> list nat -> Prop) :=
  exists n v xs, In (n,v) rs /\ p (J n) v xs.

Definition crosses J rs b := witness J rs (fun u v => leap u v b).
Definition escapes J rs := witness J rs gap.
Definition crossb J K rs b :=
  scan J K rs (fun _ _ => S b) (fun _ i j => (i <=? b) && (b <? j)).
Definition escapeb J K rs :=
  scan J K rs (fun u v => S (jump u v)) (fun v i j => i + depth v <? j).

Fixpoint limit (rs:list entry) :=
  match rs with
  | [] => 0
  | (_,v)::rest => Nat.max (depth v) (limit rest)
  end.
Definition allb J K rs := forallb (crossb J K rs) (seq 0 (S (limit rs))).
Definition totalb J K rs := allb J K rs && escapeb J K rs.

Lemma limited n v rs : In (n,v) rs -> depth v <= limit rs.
Proof.
  induction rs as [|[m w] rest ih]; cbn; [tauto|].
  intros [e|h]; [inversion e; lia|specialize (ih h); lia].
Qed.

Lemma persistent J rs b : limit rs <= b -> crosses J rs (limit rs) -> crosses J rs b.
Proof.
  intros h [n [v [xs [m t]]]].
  exists n,v,(map (raise (b-limit rs)) xs). split; [exact m|].
  replace b with (limit rs + (b-limit rs)) at 1 by lia.
  exact (leap_raise (b-limit rs) (limited m) t).
Qed.

Section Search.
Context {J:ranks} {K:width} {rs:list entry} (ok:valid J K rs).

Lemma scan_hit bound test : scan J K rs bound test = true ->
  witness J rs (fun u v xs => test v (vlevel_eval xs u) (vlevel_eval xs v) = true).
Proof.
  intros h. apply existsb_exists in h. destruct h as [[n v] [m h]].
  apply existsb_exists in h. destruct h as [ys [_ h]]. now exists n,v,ys.
Qed.

Lemma scan_complete bound test n v xs :
  In (n,v) rs -> Forall (fun x => x <= bound (J n) v) xs ->
  test v (vlevel_eval xs (J n)) (vlevel_eval xs v) = true ->
  scan J K rs bound test = true.
Proof.
  intros m cap h. destruct (on_grid (S (K n)) cap) as [ys [g same]].
  destruct (proj2 ok n v m) as [wu wv].
  apply existsb_exists. exists (n,v). split; [exact m|].
  apply existsb_exists. exists ys. split; [exact g|]. cbn [fst snd].
  rewrite (same_eval same wu), (same_eval same wv). exact h.
Qed.

Theorem cross_spec b : crossb J K rs b = true <-> crosses J rs b.
Proof.
  split.
  - intro h. destruct (scan_hit h) as [n [v [xs [m e]]]].
    exists n,v,xs. split; [exact m|]. now rewrite andb_true_iff,Nat.leb_le,Nat.ltb_lt in e.
  - intros [n [v [xs [m h]]]]. unfold crossb.
    refine (scan_complete (xs:=map (clip b) xs) m _ _).
    + apply Forall_forall. intros y mem. apply in_map_iff in mem.
      destruct mem as [x [<- _]]. unfold clip. lia.
    + rewrite andb_true_iff,Nat.leb_le,Nat.ltb_lt. exact (leap_clip h).
Qed.

Theorem escape_spec : escapeb J K rs = true <-> escapes J rs.
Proof.
  split.
  - intro h. destruct (scan_hit h) as [n [v [xs [m e]]]].
    exists n,v,xs. split; [exact m|]. now apply Nat.ltb_lt.
  - intros [n [v [xs [m h]]]]. unfold escapeb.
    refine (scan_complete (xs:=map (pulse (vlevel_eval xs (J n)) (jump (J n) v)) xs) m _ _).
    + apply Forall_forall. intros y mem. apply in_map_iff in mem.
      destruct mem as [x [<- _]]. unfold pulse. destruct (x <=? _); lia.
    + apply Nat.ltb_lt. exact (gap_pulse h).
Qed.

Theorem all_spec : allb J K rs = true <-> forall b, crosses J rs b.
Proof.
  unfold allb. rewrite forallb_forall. split.
  - intros h b. destruct (Nat.le_gt_cases b (limit rs)).
    + apply cross_spec,h,in_seq. lia.
    + apply persistent; [lia|]. apply cross_spec,h,in_seq. lia.
  - intros h b _. apply cross_spec,h.
Qed.
End Search.

Print Assumptions limited.
Print Assumptions persistent.
Print Assumptions scan_hit.
Print Assumptions scan_complete.
Print Assumptions cross_spec.
Print Assumptions escape_spec.
Print Assumptions all_spec.
