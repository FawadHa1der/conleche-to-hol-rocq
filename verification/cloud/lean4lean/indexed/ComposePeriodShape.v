(** Equality in the graph bound forces the shape of every sufficiently
    large optimizer. At each step all four calls use the newest name
    and its body is itself optimal after charging the five units. *)
From Stdlib Require Import List Arith Lia.
From Joint Require Import ComposeData ComposeOpt ComposeMax ComposePeriod.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma growth n : 2<=n -> peak (n-1)<peak n.
Proof.
  intro pos. destruct n as [|[|n]];try lia.
  destruct (witness n) as (k & d & cost & eq).
  pose proof (@upper (S (S n)) k (S d) ltac:(lia)) as bound.
  replace (S (S n)-1) with (S n) by lia. rewrite eq.
  cbn [Nat.mul] in bound. lia.
Qed.

Lemma ceiling gs n i : size gs<=S n -> nth i (scores gs) 0<=S (peak n).
Proof.
  induction gs as [|w gs ih];intro room.
  - destruct i;apply Nat.le_0_l.
  - cbn [size] in room. cbn [scores].
    destruct (appended (scores gs) (S (pay (scores gs) w)) i) as [old|new].
    + rewrite old. apply ih. lia.
    + rewrite new. apply le_n_S,bounded. lia.
Qed.

Lemma other (ds:list nat) x i : i<>length ds -> nth i (ds++[x]) 0=nth i ds 0.
Proof.
  induction ds as [|a ds ih] in i|-*;intros diff;destruct i as [|i].
  - contradiction.
  - destruct i;reflexivity.
  - reflexivity.
  - apply ih. cbn [length] in diff. lia.
Qed.

Lemma newest gs u k : size gs+length u=k -> 2<=k ->
  forall i,nth i (scores (u::gs)) 0=S (peak k) ->
    i=length gs /\ pay (scores gs) u=peak k.
Proof.
  intros room pos i hit. cbn [scores] in hit.
  destruct (Nat.eq_dec i (length (scores gs))) as [->|neq].
  - rewrite last_score in hit. split;[apply scores_length|now injection hit].
  - rewrite other in hit by assumption.
    pose proof (@ceiling gs (k-1) i ltac:(lia)). pose proof (growth pos). lia.
Qed.

Lemma tight ds w q : (forall i,nth i ds 0<=q) ->
  pay ds w=length w*q -> forall i,In i w -> nth i ds 0=q.
Proof.
  intro high. induction w as [|j w ih];intros eq i mem;[contradiction|].
  cbn [pay length Nat.mul] in eq.
  destruct (dominant ds w) as [v hit].
  assert (fit:length w*nth v ds 0<=length w*q) by (apply Nat.mul_le_mono_l,high).
  pose proof (high j).
  destruct mem as [<-|rest];[lia|apply ih;[lia|assumption]].
Qed.

Lemma constant_word (w:word) j :
  (forall i,In i w -> i=j) -> w=repeat j (length w).
Proof.
  induction w as [|a w ih];intro all;[reflexivity|].
  cbn [length repeat]. f_equal.
  - exact (all a (or_introl eq_refl)).
  - exact (ih (fun i mem=>all i (or_intror mem))).
Qed.

Lemma full n gs w :
  2<=n -> size gs+length w<=n -> pay (scores gs) w=peak n -> size gs+length w=n.
Proof.
  intros pos room hit. destruct (Nat.eq_dec (size gs+length w) n);[assumption|].
  pose proof (@bounded gs w (n-1) ltac:(lia)). pose proof (growth pos). lia.
Qed.

Lemma peel n gs u w :
  20<=n -> size (u::gs)+length w=n -> pay (scores (u::gs)) w=peak n ->
  w=repeat (length gs) 4 /\ size gs+length u=n-5 /\ pay (scores gs) u=peak (n-5).
Proof.
  intros low room hit. set (k:=size gs+length u).
  assert (total:S k+length w=n) by (unfold k;cbn [size] in room;lia).
  assert (high:forall i,nth i (scores (u::gs)) 0<=S (peak k)).
  { intro i. apply ceiling. unfold k. cbn [size]. lia. }
  destruct (dominant (scores (u::gs)) w) as [i cost].
  assert (top:length w*nth i (scores (u::gs)) 0<=length w*S (peak k))
    by (apply Nat.mul_le_mono_l,high).
  assert (four:length w=4).
  { destruct (Nat.eq_dec (length w) 4) as [yes|no];[exact yes|].
    pose proof (@unique n low k (length w) total no). lia. }
  assert (bound:pay (scores (u::gs)) w=length w*S (peak k)).
  { pose proof (@upper n k (length w) ltac:(lia)). lia. }
  assert (key:k=n-5) by lia.
  assert (all:forall j,In j w -> j=length gs /\ pay (scores gs) u=peak k).
  { intros j mem. apply (@newest gs u k eq_refl ltac:(lia)).
    exact (@tight _ _ _ high bound j mem). }
  split.
  - rewrite <-four. apply constant_word. intros j mem. exact (proj1 (all j mem)).
  - split;[exact key|]. rewrite <-key. destruct w as [|j w];[discriminate|].
    exact (proj2 (all j (or_introl eq_refl))).
Qed.

Theorem shape n gs w : 20<=n ->
  (size gs+length w<=n /\ pay (scores gs) w=peak n <->
   exists u xs,gs=u::xs /\ w=repeat (length xs) 4 /\
     size xs+length u=n-5 /\ pay (scores xs) u=peak (n-5)).
Proof.
  intro low. split.
  - intros [room hit]. destruct gs as [|u xs].
    + destruct (dominant (scores []) w) as [i cost].
      rewrite hit in cost. destruct i;cbn [scores nth] in cost;rewrite Nat.mul_0_r in cost;
        pose proof (@growth n ltac:(lia));lia.
    + exists u,xs. split;[reflexivity|].
      exact (@peel n xs u w low (@full n _ _ ltac:(lia) room hit) hit).
  - intros (u & xs & -> & -> & size_eq & cost). split.
    + rewrite repeat_length. cbn [size]. lia.
    + rewrite copies. cbn [scores]. rewrite <-scores_length,last_score,cost.
      exact (eq_sym (@force n ltac:(lia) (unique low))).
Qed.

Print Assumptions growth.
Print Assumptions ceiling.
Print Assumptions other.
Print Assumptions newest.
Print Assumptions tight.
Print Assumptions constant_word.
Print Assumptions full.
Print Assumptions peel.
Print Assumptions shape.
