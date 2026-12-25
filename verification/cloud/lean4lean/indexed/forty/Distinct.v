(** A nonempty row consumes at least one slot. Consequently at most
    one distinct price in a prefix can exceed the previous budget's
    maximum. This distinction is by price, independent of how many
    indices name the same price. *)
From Stdlib Require Import List Arith Lia.
From Joint Require Import ComposeData.
From Slots Require Import Implement Extrema Peak.
From Forty Require Hole.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma exceptional gs c : expense gs<=c ->
  exists x,forall d,In d (scores gs) -> d<=peak (c-1) \/ d=x.
Proof.
  induction gs as [|w gs ih].
  - intros _. exists 1. intros d h. contradiction.
  - rewrite spent. intro room. cbn [scores].
    destruct w as [|i w].
    + destruct (ih ltac:(lia)) as [x old]. exists x.
      intros d hit. apply in_app_or in hit as [hit|[<-|[]]].
      * now apply old.
      * left. exact (@mono 0 (c-1) (Nat.le_0_l _)).
    + exists (S (pay (scores gs) (i::w))).
      intros d hit. apply in_app_or in hit as [hit|[<-|[]]].
      * left. apply In_nth with (d:=0) in hit as (j & _ & <-).
        eapply Nat.le_trans;[apply limit|]. apply mono. cbn [length] in room. lia.
      * now right.
Qed.

(** A row either uses the exceptional price exclusively, or one
    operand can be charged at the strictly smaller budget. *)
Lemma alternatives gs c x w : expense gs<=c ->
  (forall d,In d (scores gs) -> d<=peak (c-1) \/ d=x) ->
  ComposeData.below (length gs) w ->
  (pay (scores gs) w=length w*x /\ (w=[] \/ In x (scores gs))) \/
  (1<=length w /\ pay (scores gs) w<=(length w-1)*peak c+peak (c-1)).
Proof.
  intros room unique vis. induction vis as [|i w lt rest ih].
  - left. split;[reflexivity|now left].
  - assert (hit:In (nth i (scores gs) 0) (scores gs)).
    { apply nth_In. now rewrite scores_length. }
    destruct (unique _ hit) as [cheap|high].
    + right. cbn [length pay]. split;[lia|]. replace (S (length w)-1) with (length w) by lia.
      pose proof (@budget gs w c room). lia.
    + destruct ih as [[same _]|[pos bound]].
      * left. split;[cbn [length pay];rewrite same,high,Nat.mul_succ_l;lia|].
        right. now rewrite <-high.
      * right. cbn [length pay]. split;[lia|].
        pose proof (Nat.le_trans _ _ _ (limit gs i) (mono room)) as cap.
        replace (S (length w)-1) with (S (length w-1)) by lia.
        rewrite Nat.mul_succ_l. lia.
Qed.

Theorem necessary gs d c :
  valid gs -> In d (scores gs) -> expense gs<=c -> Hole.feasible c d.
Proof.
  induction gs as [|w gs ih] in d,c|-*.
  - intros _ hit. contradiction.
  - rewrite spent. intros [vis ok] hit room. cbn [scores] in hit.
    apply in_app_or in hit as [old|[<-|[]]].
    + apply ih;[exact ok|exact old|lia].
    + assert (avail:expense gs<=c-length w) by lia.
      destruct (@exceptional gs _ avail) as [x unique].
      destruct (@alternatives gs _ x w avail unique vis) as [[same [->|mem]]|[pos bound]].
      * apply Hole.unit.
      * destruct (Nat.eq_dec (length w) 0) as [zero|nonzero].
        -- rewrite same,zero. apply Hole.unit.
        -- rewrite same. apply Hole.uniform;[lia|lia|]. now apply ih.
      * apply (@Hole.blend _ _ (length w));[exact pos|lia|now apply le_n_S].
Qed.

Print Assumptions exceptional.
Print Assumptions alternatives.
Print Assumptions necessary.
