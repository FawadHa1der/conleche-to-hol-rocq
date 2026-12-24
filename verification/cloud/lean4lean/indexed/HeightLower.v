(** Adaptive depth-zero selector triples, three parameters. When
    every coordinate is at most two, five full replies can still
    leave distinct levels indistinguishable from the diagonal. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel LevelPeak LevelAxis AdaptiveSupport
  AdaptiveTests AdaptiveOrder AdaptiveThree AdaptiveThreeTree AdaptiveLower AdaptiveExact.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

Fixpoint height (b:nat) n (t:machine n) : Prop :=
  match t with
  | done _ => True
  | @step _ q next => Forall (fun x => x <= b) q /\ forall a, height b (next a)
  end.
Definition bounded n (t:machine n) := height 2 t.

(** The certificate uses indices into AdaptiveLower.roots. *)
Definition term i := nth i roots VLZero.
Definition score q i := val q (term i).
Definition part s q a := filter (fun i => score q i =? a) s.
Definition assignments := grid 3 2.

Lemma scoped i : admitted 3 (term i).
Proof.
  apply AdaptiveLower.closed. unfold term.
  destruct (Nat.lt_ge_cases i (length roots));[apply nth_In;assumption|].
  rewrite nth_overflow by assumption. now left.
Qed.

(** An obstruction can force n further monochrome replies, leaving
    two inequivalent roots. The adversary need only answer on the
    surviving subset, which may be smaller than the whole fibre. *)
Fixpoint obstruction n s : Prop :=
  match n with
  | 0 => exists i j, In i s /\ In j s /\ ~vlevel_equiv (term i) (term j)
  | S k => forall p, In p assignments -> exists a, obstruction k (part s p a)
  end.

Lemma enlarge n s t : incl s t -> obstruction n s -> obstruction n t.
Proof.
  revert s t. induction n as [|n ih];intros s t sub h.
  - destruct h as (i & j & m & k & ne). exists i,j. auto.
  - intros p mem. destruct (h p mem) as [a c]. exists a. eapply ih;[|exact c].
    intros i m. apply filter_In in m as [e eq]. apply filter_In. auto.
Qed.

Fixpoint difficult n s : bool :=
  match s with
  | i::j::_ =>
    match n with
    | 0 => some (fun p => negb (score p i =? score p j)) assignments
    | S k => every (fun p => some (fun a => difficult k (part s p a)) [2;1;0]) assignments
    end
  | _ => false
  end.

Lemma base n s : difficult n s = true -> obstruction n s.
Proof.
  revert s. induction n as [|n ih];intros [|i [|j js]] h;try discriminate.
  - cbn [difficult] in h. destruct (@find _ _ _ h) as [p [_ diff]].
    exists i,j. split;[now left|]. split;[now right;left|]. intro eq.
    apply negb_true_iff,Nat.eqb_neq in diff. exact (diff (eq p)).
  - cbn [difficult] in h. intros p mem.
    destruct (@find _ _ _ (@apply_all _ _ _ h _ mem)) as [a [_ da]].
    exists a. apply ih,da.
Qed.

Definition covers (small big:list nat) :=
  every (fun i => existsb (Nat.eqb i) big) small.

Lemma subset s t : covers s t = true -> incl s t.
Proof.
  intros h i m. pose proof (@apply_all _ _ _ h _ m) as z.
  apply existsb_exists in z as [j [mem eq]]. apply Nat.eqb_eq in eq. now rewrite eq.
Qed.

Definition links before after :=
  every (fun s => every (fun p => some (fun a =>
    some (fun t => covers t (part s p a)) before) [2;1;0]) assignments) after.

Lemma advance n before after :
  (forall t, In t before -> obstruction n t) -> links before after = true ->
  forall s, In s after -> obstruction (S n) s.
Proof.
  intros prev ok s mem p mp. unfold links in ok.
  pose proof (@apply_all _ _ _ (@apply_all _ _ _ ok _ mem) _ mp) as z.
  destruct (@find _ _ _ z) as [a [_ hit]].
  destruct (@find _ _ _ hit) as [t [m cov]].
  exists a. exact (enlarge (subset cov) (prev t m)).
Qed.

(** Reduced witnesses. Only two levels of search are unfolded
    directly. Each higher set reuses smaller obstructions. *)
Definition bank2 :=
  [[22;23;25;28;30];
   [19;22;28;30];
   [16;23;25;30];
   [19;22;25;28];
   [13;14;26;30];
   [13;19;22;28];
   [13;16;23;25];
   [9;29;31;33];
   [1;7;9;29];
   [1;6;9;29;31];
   [6;19;29;31;33];
   [7;19;29;33];
   [4;26;30;34];
   [13;14;19;22;26];
   [13;14;19;22;30];
   [4;26;31;34];
   [1;4;6;31];
   [9;26;29;31;34];
   [13;14;22;26;28];
   [13;14;22;28;30];
   [7;19;28;33];
   [12;24;27;32];
   [2;10;12;24];
   [2;5;12;24;27];
   [5;16;24;27;32];
   [10;16;24;32];
   [13;14;16;25;26];
   [13;14;16;25;30];
   [4;27;30;34];
   [2;4;5;27];
   [12;24;27;30;34];
   [13;14;23;25;26];
   [13;14;23;25;30];
   [10;16;23;32];
   [11;18;21;32];
   [3;8;11;18;21];
   [3;10;11;18];
   [8;18;21;23;32];
   [10;18;23;32];
   [7;21;28;33];
   [3;7;8;21];
   [11;18;21;28;33];
   [13;16;19;22;25];
   [13;16;22;25;28];
   [13;19;22;23;25];
   [13;22;23;25;28]].
Definition bank3 :=
  [[16;19;22;23;25;28;30];
   [13;14;19;22;26;28;30];
   [13;14;16;23;25;26;30];
   [13;16;19;22;23;25;28];
   [1;6;7;9;19;29;31;33];
   [4;13;14;19;22;26;30;34];
   [1;4;6;9;26;29;31;34];
   [4;13;14;22;26;28;30;34];
   [7;13;14;19;22;26;28;33];
   [7;13;14;19;22;28;30;33];
   [2;5;10;12;16;24;27;32];
   [4;13;14;16;25;26;30;34];
   [2;4;5;12;24;27;30;34];
   [4;13;14;23;25;26;30;34];
   [10;13;14;16;23;25;26;32];
   [10;13;14;16;23;25;30;32];
   [3;8;10;11;18;21;23;32];
   [3;7;8;11;18;21;28;33];
   [7;13;16;19;22;25;28;33];
   [10;13;16;19;22;23;25;32];
   [7;13;19;22;23;25;28;33];
   [10;13;16;22;23;25;28;32]].
Definition bank4 :=
  [[13;14;16;19;22;23;25;26;28;30];
   [1;4;6;7;9;13;14;19;22;26;28;29;30;31;33;34];
   [2;4;5;10;12;13;14;16;23;24;25;26;27;30;32;34];
   [3;7;8;10;11;13;16;18;19;21;22;23;25;28;32;33]].
Definition initial :=
  [1;2;3;4;5;6;7;8;9;10;11;12;13;14;16;18;19;21;22;23;24;25;26;27;28;29;30;31;32;33;34].

Lemma check2 : every (difficult 2) bank2 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma check3 : links bank2 bank3 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma check4 : links bank3 bank4 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma check5 : links bank4 [initial] = true.
Proof. vm_compute. reflexivity. Qed.

Theorem blocked : obstruction 5 initial.
Proof.
  assert (h2 : forall t, In t bank2 -> obstruction 2 t).
  { intros t m. apply base. exact (@apply_all _ _ _ check2 _ m). }
  pose proof (advance h2 check3) as h3.
  pose proof (advance h3 check4) as h4.
  apply (advance h4 check5). now left.
Qed.

Lemma collision n (t:machine n) s :
  bounded t -> obstruction n s ->
  exists i j, In i s /\ In j s /\ ~vlevel_equiv (term i) (term j) /\
    ask t (row (term i) (term j) (term i)) =
    ask t (row (term i) (term i) (term i)).
Proof.
  revert s. induction t as [out|n q next ih];intros s low h.
  - destruct h as (i & j & a & b & ne). exists i,j. auto.
  - cbn [bounded height] in low. destruct low as [b cont]. destruct (on_grid 3 b) as [p [mem fit]].
    destruct (h p mem) as [a work].
    assert (share : forall i, In i (part s p a) -> In i s /\ val q (term i) = a).
    { intros i z. apply filter_In in z as [m eq]. apply Nat.eqb_eq in eq.
      split;[assumption|]. rewrite <-(@same_eval 3 q p fit (term i) (proj1 (scoped i))).
      exact eq. }
    destruct (ih (a,a,a) _ (cont _) work) as (i & j & a1 & a2 & ne & same).
    destruct (share i a1) as [m eq],(share j a2) as [k eq'].
    exists i,j. split;[assumption|]. split;[assumption|]. split;[assumption|].
    cbn [ask]. unfold row at 1 3. rewrite eq,eq'. exact same.
Qed.

Theorem lower (t:machine 5) : bounded t -> ~solves t.
Proof.
  intros low works. destruct (collision low blocked) as (i & j & _ & _ & ne & same).
  pose proof (scoped i) as hu. pose proof (scoped j) as hv.
  apply ne. refine (proj1 (proj1 (works _ _ _ hu hv hu) _)). rewrite same.
  apply (proj2 (works _ _ _ hu hu hu)). split;apply vlevel_equiv_refl.
Qed.

Print Assumptions scoped.
Print Assumptions enlarge.
Print Assumptions base.
Print Assumptions subset.
Print Assumptions advance.
Print Assumptions check2.
Print Assumptions check3.
Print Assumptions check4.
Print Assumptions check5.
Print Assumptions blocked.
Print Assumptions collision.
Print Assumptions lower.
