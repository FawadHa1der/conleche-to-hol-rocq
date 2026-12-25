(** Row and operand budgets together. Each new word can use the
    highest previous score once per occurrence. A row with no
    operands contributes one. The upper bound needs no visibility
    hypothesis because absent references have score zero. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From Joint Require Import ComposeData.
From Joint Require ComposeMax.
From Peel Require Family.
From Slots Require Import Implement.
From Slots Require Extrema.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition term (prev:list N) c k :=
  N.succ (N.of_nat k * nth (c-k) prev 0%N).
Definition next (prev:list N) c :=
  fold_right N.max (nth c prev 0%N) (map (term prev c) (seq 0 (S c))).

(** Newest row first. The zero-row slice is identically zero. *)
Fixpoint levels r width : list (list N) :=
  match r with
  | 0=>[[]]
  | S i=>let old:=levels i width in
     map (next (hd [] old)) (seq 0 (S width)) :: old
  end.
Definition last r width c := nth c (hd [] (levels r width)) 0%N.

Lemma lookup f c n start : c<n ->
  nth c (map f (seq start n)) 0%N=f (start+c).
Proof.
  induction c as [|c ih] in n,start|-*;destruct n;intro small;try lia.
  - cbn [seq map nth]. now rewrite Nat.add_0_r.
  - cbn [seq map nth]. rewrite ih by lia. f_equal. lia.
Qed.

Lemma row r width c : c<=width ->
  last (S r) width c=next (hd [] (levels r width)) c.
Proof.
  intro room. unfold last. cbn [levels hd]. rewrite lookup by lia. reflexivity.
Qed.

Lemma old (x:N) xs : (x<=fold_right N.max x xs)%N.
Proof.
  induction xs as [|y xs ih];[apply N.le_refl|].
  exact (N.le_trans _ _ _ ih (N.le_max_r _ _)).
Qed.

Lemma choice (x y:N) xs : In y xs -> (y<=fold_right N.max x xs)%N.
Proof.
  induction xs as [|z xs ih];[contradiction|].
  intros [<-|mem];[apply N.le_max_l|]. exact (N.le_trans _ _ _ (ih mem) (N.le_max_r _ _)).
Qed.

Lemma prior r width c : c<=width -> (last r width c<=last (S r) width c)%N.
Proof. intro room. rewrite row by assumption. unfold next. apply old. Qed.

Lemma gate r width c k : c<=width -> k<=c ->
  (N.succ (N.of_nat k * last r width (c-k))<=last (S r) width c)%N.
Proof.
  intros room le. rewrite row by assumption. apply choice.
  change (In (term (hd [] (levels r width)) c k)
             (map (term (hd [] (levels r width)) c) (seq 0 (S c)))).
  apply in_map. apply in_seq. lia.
Qed.

Lemma upper gs r c width i :
  expense gs<=c -> length gs<=r -> c<=width ->
  (N.of_nat (nth i (scores gs) 0%nat)<=last r width c)%N.
Proof.
  induction gs as [|w gs ih] in r,c,i|-*;intros room size within.
  - destruct i;apply N.le_0_l.
  - cbn [length] in size. destruct r as [|r];[lia|]. rewrite Extrema.spent in room.
    cbn [scores].
    destruct (ComposeMax.appended (scores gs) (S (pay (scores gs) w)) i) as [-> | ->].
    + eapply N.le_trans;[|apply prior;exact within]. apply ih;lia.
    + destruct (ComposeMax.dominant (scores gs) w) as [j dom].
      eapply N.le_trans;[|exact (@gate r width c (length w) within ltac:(lia))].
      rewrite Nat2N.inj_succ. apply (proj1 (N.succ_le_mono _ _)).
      eapply N.le_trans with (N.of_nat (length w*nth j (scores gs) 0));[lia|].
      rewrite Nat2N.inj_mul. apply N.mul_le_mono_l. apply ih;lia.
Qed.

(** Cache exactly the finite rectangle used by the small searches.
    Outside that rectangle compute an appropriately sized table. *)
Definition cache := Eval vm_compute in (levels 14 31).
Lemma cached : cache=levels 14 31.
Proof. vm_compute. reflexivity. Qed.

Lemma skip n r width : nth n (levels (n+r) width) []=hd [] (levels r width).
Proof.
  induction n as [|n ih];[destruct r;reflexivity|]. exact ih.
Qed.

Definition peak r c :=
  if (r<=?14) && (c<=?31) then nth c (nth (14-r) cache []) 0%N else last r c c.

Theorem bound gs r c i : expense gs<=c -> length gs<=r ->
  (N.of_nat (nth i (scores gs) 0%nat)<=peak r c)%N.
Proof.
  intros cost len. unfold peak. destruct ((_<=?_) && (_<=?_)) eqn:small.
  - apply andb_true_iff in small as [rows cols]. apply Nat.leb_le in rows,cols.
    assert (same:nth (14-r) cache []=hd [] (levels r 31)).
    { rewrite cached,<-(@skip (14-r) r 31). now replace (14-r+r) with 14 by lia. }
    rewrite same. exact (@upper gs r c 31 i cost len cols).
  - exact (@upper gs r c c i cost len (Nat.le_refl _)).
Qed.

Example budgets : peak 10 31=96597%N /\ peak 11 31=122469%N /\ peak 11 30=91853%N.
Proof. vm_compute. repeat split. Qed.

Lemma selected x xs :
  fold_right N.max x xs=x \/ In (fold_right N.max x xs) xs.
Proof.
  induction xs as [|a xs ih];[now left|]. cbn [fold_right].
  destruct (N.max_dec a (fold_right N.max x xs)) as [-> | ->].
  - right. now left.
  - destruct ih;[now left|right;now right].
Qed.

Lemma optimum r width c : c<=width ->
  last (S r) width c=last r width c \/
  exists k,k<=c /\ last (S r) width c=N.succ (N.of_nat k * last r width (c-k)).
Proof.
  intro room. rewrite row by assumption. unfold next.
  destruct (selected (last r width c)
    (map (term (hd [] (levels r width)) c) (seq 0 (S c)))) as [eq|hit].
  - now left.
  - apply in_map_iff in hit as (k & eq & small). apply in_seq in small.
    right. exists k. split;[lia|exact (eq_sym eq)].
Qed.

Lemma realize r width c : c<=width ->
  exists gs j,valid gs /\ expense gs<=c /\ length gs<=S r /\ j<length gs /\
    N.of_nat (pay (scores gs) [j])=last (S r) width c.
Proof.
  intro room. induction r as [|r ih] in c,room|-*.
  - exists [[]],0. split;[split;[constructor|exact I]|].
    split;[apply Nat.le_0_l|]. split;[constructor|]. split;[constructor|].
    assert (unit:forall k,last 0 width k=0%N) by (intros [|k];reflexivity).
    destruct (@optimum 0 width c room) as [zero|(k & _ & eq)].
    + pose proof (@gate 0 width c 0 room (Nat.le_0_l _)) as one.
      rewrite zero,!unit in one. change (1<=0)%N in one. lia.
    + now rewrite eq,unit,N.mul_0_r.
  - destruct (@optimum (S r) width c room) as [same|(k & le & eq)].
    + destruct (ih c room) as (gs & j & ok & cost & len & lt & hit).
      exists gs,j. rewrite same. repeat split;auto;lia.
    + destruct (ih (c-k) ltac:(lia)) as (gs & j & ok & cost & len & lt & hit).
      exists (repeat j k::gs),(length gs). split.
      * split;[|exact ok]. apply Forall_forall. intros x mem.
        apply repeat_spec in mem. now subst.
      * split;[rewrite Extrema.spent,repeat_length;lia|].
        split;[cbn [length];lia|]. split;[cbn [length];lia|].
        refine (eq_trans (f_equal N.of_nat (@Implement.row gs j k lt)) _).
        rewrite Nat2N.inj_succ,Nat2N.inj_mul,hit. exact (eq_sym eq).
Qed.

Theorem attained r c : 0<r ->
  exists gs j,valid gs /\ expense gs<=c /\ length gs<=r /\ j<length gs /\
    N.of_nat (pay (scores gs) [j])=peak r c.
Proof.
  intros pos. unfold peak. destruct ((_<=?_) && (_<=?_)) eqn:small.
  - apply andb_true_iff in small as [rows cols]. apply Nat.leb_le in rows,cols.
    assert (same:nth (14-r) cache []=hd [] (levels r 31)).
    { rewrite cached,<-(@skip (14-r) r 31). now replace (14-r+r) with 14 by lia. }
    rewrite same. destruct r as [|r];[lia|]. exact (@realize r 31 c cols).
  - destruct r as [|r];[lia|]. exact (@realize r c c (Nat.le_refl _)).
Qed.

Theorem typed r c : 0<r ->
  exists gs j ds d,expense gs<=c /\ length gs<=r /\
    Family.instance gs j ds d /\ N.of_nat d=peak r c.
Proof.
  intro pos. destruct (@attained r c pos) as (gs & j & ok & cost & len & lt & hit).
  destruct (@Implement.implement gs j ok lt) as [ds yes].
  exists gs,j,ds,(pay (scores gs) [j]). auto.
Qed.

Print Assumptions lookup.
Print Assumptions row.
Print Assumptions old.
Print Assumptions choice.
Print Assumptions prior.
Print Assumptions gate.
Print Assumptions upper.
Print Assumptions cached.
Print Assumptions skip.
Print Assumptions bound.
Print Assumptions budgets.
Print Assumptions selected.
Print Assumptions optimum.
Print Assumptions realize.
Print Assumptions attained.
Print Assumptions typed.
