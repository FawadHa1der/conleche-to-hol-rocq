(** Finite inventories for the entire tree grammar. We enumerate by
    half the number of nodes above the fixed four-node base case.
    A zero numeral is permitted and consumes two units. *)
From Stdlib Require Import List Arith Lia.
From Grove Require Import Forest.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Fixpoint weight q :=
  match q with num r=>r+2 | join l r=>weight l + weight r end.
Fixpoint bill x :=
  match x with base=>0 | push q y=>weight q + bill y end.

Lemma large q : 2<=weight q.
Proof. induction q; cbn [weight];lia. Qed.

Lemma cost_weight q : cost q=2*weight q.
Proof. induction q; cbn [cost weight];lia. Qed.

Lemma size_bill x : size x=4+2*bill x.
Proof. induction x;[reflexivity|]. cbn [size bill]. rewrite cost_weight. lia. Qed.

Definition cross {A B C:Type} (build:A->B->C) (xs:list A) (ys:list B):=
  flat_map (fun x=>map (build x) ys) xs.

Lemma member {A B C:Type} (build:A->B->C) (xs:list A) (ys:list B) z :
  In z (cross build xs ys) <-> exists x y,In x xs /\ In y ys /\ z=build x y.
Proof.
  unfold cross. rewrite in_flat_map. split.
  - intros (x&px&q). apply in_map_iff in q as (y&e&py). now exists x,y.
  - intros (x&y&px&py&->). exists x. split;[assumption|now apply in_map].
Qed.

Definition leaf w:=if 2<=?w then [num (w-2)] else [].
Definition fork f w i:=cross join (f i) (f (w-i)).
Fixpoint blocks f w:=
  match f with
  | 0=>[]
  | S p=>leaf w ++ flat_map (fork (blocks p) w) (seq 2 (w-3))
  end.

Definition start w:=if w=?0 then [base] else [].
Definition row f i:=cross push (blocks (S f) i).
Fixpoint inputs f w:=
  match f with
  | 0=>start w
  | S p=>start w ++ flat_map (fun i=>row p i (inputs p (w-i))) (seq 2 (w-1))
  end.

Definition through w:=flat_map (inputs (w/2)) (seq 0 (S w)).

Lemma leaf_weight w q : In q (leaf w) -> weight q=w.
Proof.
  unfold leaf. destruct (Nat.leb_spec 2 w);[|contradiction].
  intros [<-|[]]. cbn [weight]. lia.
Qed.

Lemma blocks_weight f w q : In q (blocks f w) -> weight q=w.
Proof.
  induction f as [|f ih] in w,q|-*;[contradiction|].
  cbn [blocks]. rewrite in_app_iff,in_flat_map.
  intros [l|(i&bound&ok)];[now apply leaf_weight|].
  unfold fork in ok. apply member in ok as (x&y&px&py&->).
  cbn [weight]. rewrite (ih _ _ px),(ih _ _ py). apply in_seq in bound. lia.
Qed.

Lemma start_bill w x : In x (start w) -> bill x=w.
Proof.
  unfold start. destruct (Nat.eqb_spec w 0);[subst|contradiction].
  now intros [<-|[]].
Qed.

Lemma inputs_bill f w x : In x (inputs f w) -> bill x=w.
Proof.
  induction f as [|f ih] in w,x|-*;[apply start_bill|].
  cbn [inputs]. rewrite in_app_iff,in_flat_map.
  intros [l|(i&bound&ok)];[now apply start_bill|].
  unfold row in ok. apply member in ok as (q&y&pq&py&->).
  cbn [bill]. rewrite (blocks_weight _ _ _ pq),(ih _ _ py). apply in_seq in bound. lia.
Qed.

Lemma blocks_complete q f : weight q < 2*S f -> In q (blocks f (weight q)).
Proof.
  induction q as [r|l ih r j] in f|-*;destruct f as [|f];intro ok.
  - exfalso. pose proof (large (num r)). lia.
  - cbn [blocks]. apply in_or_app. left. unfold leaf.
    rewrite (proj2 (Nat.leb_le _ _) (large (num r))).
    cbn [weight]. replace (r+2-2) with r by lia. now left.
  - exfalso. pose proof (large (join l r)). lia.
  - cbn [blocks]. apply in_or_app. right. apply in_flat_map.
    pose proof (large l). pose proof (large r). cbn [weight] in *.
    exists (weight l). split;[apply in_seq;lia|].
    unfold fork. replace (weight l+weight r-weight l) with (weight r) by lia.
    apply member. exists l,r. split;[apply ih;lia|]. split;[apply j;lia|reflexivity].
Qed.

Lemma inputs_complete x f : bill x < 2*S f -> In x (inputs f (bill x)).
Proof.
  induction x as [|q y ih] in f|-*;destruct f as [|f];intro ok.
  - now left.
  - now left.
  - exfalso. pose proof (large q). cbn [bill] in ok. lia.
  - cbn [inputs]. apply in_or_app. right. apply in_flat_map.
    pose proof (large q). cbn [bill] in *. exists (weight q). split;[apply in_seq;lia|].
    unfold row. replace (weight q+bill y-weight q) with (bill y) by lia.
    apply member. exists q,y. split;[apply blocks_complete;lia|]. split;[apply ih;lia|reflexivity].
Qed.

Theorem exact w x : In x (through w) <-> size x<=4+2*w.
Proof.
  unfold through. rewrite in_flat_map,size_bill. split.
  - intros (i&bound&ok). rewrite (inputs_bill _ _ _ ok). apply in_seq in bound. lia.
  - intro le. exists (bill x). split;[apply in_seq;lia|]. apply inputs_complete.
    pose proof (Nat.div_mod w 2 ltac:(lia)). pose proof (Nat.mod_upper_bound w 2 ltac:(lia)). lia.
Qed.

Print Assumptions large.
Print Assumptions cost_weight.
Print Assumptions size_bill.
Print Assumptions member.
Print Assumptions leaf_weight.
Print Assumptions blocks_weight.
Print Assumptions start_bill.
Print Assumptions inputs_bill.
Print Assumptions blocks_complete.
Print Assumptions inputs_complete.
Print Assumptions exact.
