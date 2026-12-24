(** Characterize the exact maximizer at the first separating size.
    Other graphs of that size may still exceed the normal limit. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import WhnfPolicy.
From Joint Require Import ComposeData ComposeOpt ComposeMax ComposePeriod ComposePeriodShape.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition nine : graph :=
  [repeat 7 4;repeat 6 4;repeat 5 4;repeat 4 4;repeat 3 4;repeat 2 3;repeat 1 3;repeat 0 2;[]].
Definition top := repeat 8 4.

Definition forced n d := forallb
  (fun i=>(i=?d) || (i*S (peak (n-1-i)) <? peak n)) (seq 0 n).

Lemma only n d k a : forced n d=true ->
  S k+a=n -> peak n=a*S (peak k) -> a=d.
Proof.
  intros test cost hit. unfold forced in test. rewrite forallb_forall in test.
  specialize (test a ltac:(apply in_seq;lia)).
  apply orb_true_iff in test as [yes|no];[now apply Nat.eqb_eq|].
  replace (n-1-a) with k in no by lia. apply Nat.ltb_lt in no. lia.
Qed.

Lemma fresh xs u j : size xs+length u=0 ->
  nth j (scores (u::xs)) 0=S (peak 0) ->
    j=length xs /\ pay (scores xs) u=peak 0.
Proof.
  destruct xs,u;cbn [size length];intros cost;try lia.
  destruct j as [|[|j]];[auto|discriminate|discriminate].
Qed.

Lemma small_step n d gs w : 2<=n -> 0<d -> n-1-d<>1 -> forced n d=true ->
  size gs+length w=n -> pay (scores gs) w=peak n ->
  exists u xs,gs=u::xs /\ w=repeat (length xs) d /\
     size xs+length u=n-1-d /\ pay (scores xs) u=peak (n-1-d).
Proof.
  intros low pos skip arity room hit. destruct gs as [|u gs].
  { destruct (dominant (scores []) w) as [i cost].
    rewrite hit in cost. destruct i;cbn [scores nth] in cost;rewrite Nat.mul_0_r in cost;
      pose proof (@growth n low);lia. }
  exists u,gs. split;[reflexivity|].
  set (k:=size gs+length u).
  assert (total:S k+length w=n) by (unfold k;cbn [size] in room;lia).
  assert (high:forall i,nth i (scores (u::gs)) 0<=S (peak k)).
  { intro i. apply ceiling. unfold k. cbn [size]. lia. }
  destruct (dominant (scores (u::gs)) w) as [i cost].
  assert (upper_bound:length w*nth i (scores (u::gs)) 0<=length w*S (peak k))
    by (apply Nat.mul_le_mono_l,high).
  assert (bound:pay (scores (u::gs)) w=length w*S (peak k)).
  { pose proof (@upper n k (length w) ltac:(lia)). lia. }
  assert (width:length w=d) by (apply (@only n d k (length w) arity total);congruence).
  assert (key:k=n-1-d) by lia.
  assert (all:forall j,In j w -> j=length gs /\ pay (scores gs) u=peak k).
  { intros j mem. pose proof (@tight _ _ _ high bound j mem) as keyj.
    destruct (Nat.eq_dec k 0) as [zero|many].
    - rewrite zero in keyj|-*. exact (@fresh gs u j zero keyj).
    - exact (@newest gs u k eq_refl ltac:(lia) j keyj). }
  split.
  - rewrite <-width. apply constant_word. intros j mem. exact (proj1 (all j mem)).
  - split;[exact key|]. rewrite <-key. destruct w as [|j w];[cbn [length] in width;lia|].
    exact (proj2 (all j (or_introl eq_refl))).
Qed.

Theorem unique gs w : size gs+length w<=41 -> pay (scores gs) w=peak 41 ->
  gs=nine /\ w=top.
Proof.
  intros le hit.
  destruct (proj1 (@shape 41 gs w ltac:(lia))
    (conj le hit)) as (w41 & g41 & -> & -> & len41 & pay41).
  destruct (proj1 (@shape 36 g41 w41 ltac:(lia))
    (conj (Nat.eq_le_incl _ _ len41) pay41)) as (w36 & g36 & -> & -> & len36 & pay36).
  destruct (proj1 (@shape 31 g36 w36 ltac:(lia))
    (conj (Nat.eq_le_incl _ _ len36) pay36)) as (w31 & g31 & -> & -> & len31 & pay31).
  destruct (proj1 (@shape 26 g31 w31 ltac:(lia))
    (conj (Nat.eq_le_incl _ _ len31) pay31)) as (w26 & g26 & -> & -> & len26 & pay26).
  destruct (proj1 (@shape 21 g26 w26 ltac:(lia))
    (conj (Nat.eq_le_incl _ _ len26) pay26)) as (w21 & g21 & -> & -> & len21 & pay21).
  destruct (@small_step 16 4 g21 w21 ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(vm_compute;reflexivity) len21 pay21) as (w16 & g16 & -> & -> & len16 & pay16).
  destruct (@small_step 11 3 g16 w16 ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(vm_compute;reflexivity) len16 pay16) as (w11 & g11 & -> & -> & len11 & pay11).
  destruct (@small_step 7 3 g11 w11 ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(vm_compute;reflexivity) len11 pay11) as (w7 & g7 & -> & -> & len7 & pay7).
  destruct (@small_step 3 2 g7 w7 ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(vm_compute;reflexivity) len7 pay7) as (w3 & g3 & -> & -> & len3 & pay3).
  destruct g3,w3;cbn [size length] in len3;[now split|discriminate|discriminate|discriminate].
Qed.

Theorem maximum :
  valid nine /\ below (length nine) top /\ size nine+length top=41 /\
  pay (scores nine) top=peak 41.
Proof.
  destruct (optimal 41) as (gs & w & graph_ok & seen & _ & _ & weight & paid).
  destruct (@unique gs w ltac:(rewrite weight;apply Nat.le_refl) paid) as [-> ->].
  exact (conj graph_ok (conj seen (conj weight paid))).
Qed.

Theorem window :
  normal_whnf_rounds<=pay (scores nine) top /\ pay (scores nine) top<eager_whnf_rounds.
Proof. rewrite (proj2 (proj2 (proj2 maximum))). exact crossing. Qed.

Print Assumptions only.
Print Assumptions fresh.
Print Assumptions small_step.
Print Assumptions unique.
Print Assumptions maximum.
Print Assumptions window.
