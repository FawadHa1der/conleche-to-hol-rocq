(** Equality in the operand-budget bound. Beyond the small initial
    cases the last gate is forced to be ternary and every argument
    must attain the previous peak. *)
From Stdlib Require Import List Arith Lia.
From Joint Require Import ComposeData.
From Slots Require Import Peak.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma wide c k : 4<=k -> S (k*peak c)<peak (c+k).
Proof.
  intro large. destruct (Nat.eq_dec k 4) as [->|neq].
  - pose proof (proj2 (short c)).
    pose proof (proj2 (short (c+2))) as twice.
    replace (c+2+2) with (c+4) in twice by lia. lia.
  - pose proof (step c (k-3)).
    pose proof (triple (c+(k-3))) as thrice.
    replace (c+(k-3)+3) with (c+k) in thrice by lia. nia.
Qed.

Lemma narrow c k : k<=2 -> 8<=c+k -> S (k*peak c)<peak (c+k).
Proof.
  intros width large. destruct (le_dec 8 c) as [many|few].
  - set (i:=c-3).
    assert (lo:5<=i) by (unfold i;lia).
    replace c with (i+3) by (unfold i;lia).
    replace (i+3+k) with (i+k+3) by lia.
    rewrite !recurrence by lia. pose proof (step i k). nia.
  - assert (c=6 /\ k=2 \/ c=7 /\ k=1 \/ c=7 /\ k=2) by lia.
    destruct H as [[-> ->]|[[-> ->]|[-> ->]]];vm_compute;lia.
Qed.

Theorem arity c k : S (k*peak c)=peak (c+k) ->
  k<=3 /\ (8<=c+k -> k=3).
Proof.
  intro exact. destruct (le_dec 4 k) as [many|few].
  - pose proof (@wide c k many). lia.
  - split;[lia|]. intro large. destruct (le_dec k 2) as [small|];[|lia].
    pose proof (@narrow c k small large). lia.
Qed.

Lemma maximum ds w p : (forall j,In j w -> nth j ds 0<=p) ->
  pay ds w<=length w*p /\ (pay ds w=length w*p <-> forall j,In j w -> nth j ds 0=p).
Proof.
  induction w as [|j w ih];intro bound.
  - cbn. intuition.
  - destruct (ih (fun x h=>bound x (or_intror h))) as [upper tight].
    specialize (bound j (or_introl eq_refl)).
    cbn [length pay]. rewrite Nat.mul_succ_l. split;[lia|]. split.
    + intros eq x [<-|member];[lia|].
      apply tight;[lia|assumption].
    + intro all. rewrite (all j (or_introl eq_refl)).
      rewrite (proj2 tight (fun x h=>all x (or_intror h))). lia.
Qed.

Theorem newest c ds w : 8<=c+length w ->
  (forall j,In j w -> nth j ds 0<=peak c) ->
  (S (pay ds w)=peak (c+length w) <->
    length w=3 /\ forall j,In j w -> nth j ds 0=peak c).
Proof.
  intros large bound.
  destruct (@maximum ds w (peak c) bound) as [upper tight].
  pose proof (step c (length w)) as fee.
  split.
  - intro eq.
    split;[exact (proj2 (@arity c (length w) ltac:(lia)) large)|now apply tight;lia].
  - intros [width all]. rewrite (proj2 tight all),width,recurrence by lia. reflexivity.
Qed.

Corollary repeated c ds w i : 8<=c+length w ->
  (forall j,In j w -> nth j ds 0<=peak c) ->
  (forall j,In j w -> nth j ds 0=peak c -> j=i) ->
  S (pay ds w)=peak (c+length w) -> w=[i;i;i].
Proof.
  intros large bound unique hit.
  destruct (proj1 (@newest c ds w large bound) hit) as [len top].
  assert (same:forall j,In j w -> j=i) by (intros j m;exact (unique j m (top j m))).
  destruct w as [|a [|b [|d [|e w]]]];try discriminate.
  rewrite (same a ltac:(now left)),(same b ltac:(right;now left)),(same d ltac:(right;right;now left)).
  reflexivity.
Qed.

Print Assumptions wide.
Print Assumptions narrow.
Print Assumptions arity.
Print Assumptions maximum.
Print Assumptions newest.
Print Assumptions repeated.
