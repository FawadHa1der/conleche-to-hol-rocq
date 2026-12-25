(** The chronological dictionaries need not agree even on the order
    of reachable names. Equal named words still have identical scores
    and callback failure offsets. A one-way lookup extension suffices. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData PickTable.
From Joint Require PickRead PickHook.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition agree ns gs ms hs :=
  forall i j, i<length gs -> j<length hs -> at_name ns i=at_name ms j ->
  nth i (scores gs) 0=nth j (scores hs) 0 /\
  nth i (PickHook.marks ns gs) None=nth j (PickHook.marks ms hs) None.

Definition stop ns gs w := PickHook.offset (scores gs) (PickHook.marks ns gs) w.

Lemma words ns gs ms hs w v :
  agree ns gs ms hs -> below (length gs) w -> below (length hs) v ->
  map (at_name ns) w=map (at_name ms) v ->
  pay (scores gs) w=pay (scores hs) v /\ stop ns gs w=stop ms hs v.
Proof.
  intros match_rows left. revert v. induction left as [|i u lt _ ih];
    intros [|j v] bound same;try discriminate;[split;reflexivity|].
  cbn [map] in same. injection same as head tail.
  inversion bound as [|? ? small rest];subst.
  destruct (match_rows _ _ lt small head) as [cost hook].
  destruct (ih v rest tail) as [price offset].
  split;[now rewrite !pay_cons,cost,price|].
  unfold stop in *. destruct u,v;try discriminate;cbn [PickHook.offset];
    first [exact hook|rewrite cost;exact (f_equal (PickHook.advance _) offset)].
Qed.

Lemma position ms b env hs j : valid hs -> PickRead.visible ms b env hs -> j<length hs ->
  exists ys w, length ys=j /\ valid ys /\ PickRead.visible ms b env ys /\
    below (length ys) w /\ find_decl (at_name ms j) env=Some (node ms b j w) /\
    nth j (scores hs) 0=S (pay (scores ys) w) /\
    nth j (PickHook.marks ms hs) None=PickHook.next ms j (stop ms ys w).
Proof.
  induction hs as [|w ys ih];[cbn;lia|].
  intros [bound good] [vis hit] small. cbn [length] in small.
  cbn [scores PickHook.marks]. destruct (Nat.eq_dec j (length ys)) as [->|ne].
  - rewrite !app_nth2 by (rewrite ?scores_length,?PickHook.size;lia).
    rewrite scores_length,PickHook.size,Nat.sub_diag.
    exists ys,w. split;[reflexivity|]. repeat split;assumption || reflexivity.
  - rewrite !app_nth1 by (rewrite ?scores_length,?PickHook.size;lia). apply ih;auto;lia.
Qed.

Lemma named ns ms w v : calls ns w (EBVar 0)=calls ms v (EBVar 0) ->
  map (at_name ns) w=map (at_name ms) v.
Proof.
  induction w as [|i w ih] in v|-*;destruct v as [|j v];try discriminate;[reflexivity|].
  cbn [calls map]. unfold call. intro hit. injection hit as eq rest. now rewrite eq,(ih _ rest).
Qed.

Theorem rows ns a env gs ms b other hs :
  (forall n d,find_decl n env=Some d -> find_decl n other=Some d) ->
  valid gs -> PickRead.visible ns a env gs ->
  valid hs -> PickRead.visible ms b other hs -> agree ns gs ms hs.
Proof.
  intro preserves. induction gs as [|w xs ih] in hs|-*.
  - unfold agree. cbn [length]. lia.
  - intros [bounds good] [seen found] valid2 seen2 i j small lt head.
    cbn [length] in small. cbn [scores PickHook.marks].
    destruct (Nat.eq_dec i (length xs)) as [->|ne].
    + rewrite !app_nth2 by (rewrite ?scores_length,?PickHook.size;lia).
      rewrite scores_length,PickHook.size,Nat.sub_diag. cbn [nth].
      destruct (@position ms b other hs j valid2 seen2 lt)
        as (prefix & ys & len & ok & vis & v & eq & failure & marker).
      pose proof (preserves _ _ found) as same.
      rewrite head,eq in same.
      assert (word_eq:map (at_name ns) w=map (at_name ms) ys).
      { apply named. unfold node,exposed,entry,value in same. congruence. }
      destruct (words (ih prefix good seen ok vis) bounds v word_eq) as [price offset].
      rewrite failure,price,marker. unfold PickHook.next. rewrite head.
      unfold stop in *. now rewrite offset.
    + rewrite !app_nth1 by (rewrite ?scores_length,?PickHook.size;lia).
      exact (ih hs good seen valid2 seen2 i j ltac:(lia) lt head).
Qed.

Theorem invariant ns a env gs ms b other hs w v :
  (forall n d,find_decl n env=Some d -> find_decl n other=Some d) ->
  PickRead.accept ns a env=Some gs -> PickRead.accept ms b other=Some hs ->
  below (length gs) w -> below (length hs) v ->
  map (at_name ns) w=map (at_name ms) v ->
  pay (scores gs) w=pay (scores hs) v /\ stop ns gs w=stop ms hs v.
Proof.
  intros preserves left right.
  apply PickRead.slice in left as [_ [_ [good seen]]],right as [_ [_ [ok vis]]].
  exact (@words ns gs ms hs w v (@rows ns a env gs ms b other hs preserves good seen ok vis)).
Qed.

Print Assumptions words.
Print Assumptions position.
Print Assumptions named.
Print Assumptions rows.
Print Assumptions invariant.
