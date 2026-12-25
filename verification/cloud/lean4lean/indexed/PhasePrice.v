(** A two-round strategy that asks for the marker price in round
    one needs at least A+3 queries. If any ordinary edit escapes
    round one, follow it into the wall's second batch. Otherwise
    the first batch already pays for all ordinary edits. Either way
    one positive edit must also be tested against the blocked and
    raised variants on this same transcript. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel.
From Joint Require Import SharedLevel WindowCount SupportWeight MarkerCount
  RidgeWorld RidgeWitness.
From Joint Require GuardLimit MarkerSplit GuardDrop DepthTotal GuardRaise
  RidgeLower PhaseBarrier PhaseBlock PeakMachine PeakStatic.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.
Local Abbreviation amount := MarkerSplit.charge.
Local Abbreviation full h x := (code h x=repeat true h).
Local Abbreviation answer := PeakStatic.answer.
Local Abbreviation total := PeakMachine.total.

Lemma omit (x:list nat) qs : In x qs ->
  exists rest,S (length rest)=length qs /\ forall z, In z qs -> z<>x -> In z rest.
Proof.
  intros mem. apply in_split in mem as [l [r ->]]. exists (l++r).
  split;[rewrite !length_app;cbn [length];lia|]. intros z hit ne.
  rewrite in_app_iff in hit |- *. cbn [In] in hit. intuition congruence.
Qed.

Lemma sep qs u v : answer qs u<>answer qs v ->
  exists x, In x qs /\ val x u<>val x v.
Proof.
  induction qs as [|x qs ih];[intro diff;exfalso;apply diff;reflexivity|]. cbn [answer map]. intro diff.
  destruct (Nat.eq_dec (val x u) (val x v)) as [eq|ne].
  - destruct ih as [y [mem test]];[intro same;apply diff;f_equal;assumption|]. exists y. now split;[right|].
  - exists x. now split;[left|].
Qed.

Definition ordinary h k qs := forall t,In t (tickets h k) ->
  answer qs (fixup h k t)<>answer qs (wall h k).

Lemma pack h k qs t p : 0<h -> In t (tickets h k) -> ordinary h k qs ->
  In p qs -> full h p -> nth (h+k) p 0<=val p (wall h k) ->
  answer qs (fixup h k t)<>answer qs (PhaseBlock.block h k t) ->
  answer qs (fixup h k t)<>answer qs (GuardRaise.shift (fixup h k t)) ->
  amount h k+3<=length qs.
Proof.
  intros pos label all mem fp low blocked raised.
  destruct (sep blocked) as [y [my diff]].
  destruct (@PhaseBlock.delayed h k t y pos label diff) as [fy hi].
  destruct (sep raised) as [z [mz off]].
  assert (zero:val z (wall h k)=0).
  { destruct (Nat.eq_dec (val z (wall h k)) 0);[assumption|].
    exfalso. apply off. symmetry. apply GuardRaise.unchanged,live;lia. }
  destruct (@omit p qs mem) as [ps [lp take]].
  destruct (@omit z ps (take _ mz ltac:(intro eq;subst z;pose proof
    (@PhaseBarrier.lit_full h k p pos fp);lia))) as [zs [lz keep]].
  assert (bound:S (amount h k)<=length zs).
  { apply RidgeLower.extra.
    - exists y. split;[|assumption]. apply keep.
      + apply take;[exact my|intro eq;subst y;lia].
      + intro eq;subst z. pose proof (@PhaseBarrier.lit_full h k y pos fy). lia.
    - intros s listed. destruct (sep (all s listed)) as [x [mx changed]].
      pose proof (@changes h k s x pos changed) as hit.
      exists x. split;[|exact hit]. apply keep.
      + apply take;[exact mx|intro eq;subst x;exact (GuardDrop.missing listed hit fp)].
      + intro eq;subst x. pose proof (@under h k s pos z). lia. }
  lia.
Qed.

Lemma joined (l r l' r':list nat) : l++r=l'++r' -> length l=length l' ->
  l=l' /\ r=r'.
Proof.
  revert l'. induction l as [|x l ih];intros [|y ys] equal len;
    cbn [length app] in *;try discriminate;[auto|].
  injection equal as -> tail. destruct (ih ys tail ltac:(lia)) as [-> ->]. auto.
Qed.

Section Two.
Variables (h k D:nat) (xs:list (list nat)) (ys:list nat->list (list nat))
  (read:list nat->list nat->bool).
Hypothesis pos:0<h.
Hypothesis deep:S (width h k)<=D.
Hypothesis ok:forall u,vlevel_wf (width h k) u -> depth u<=D ->
  let rs:=answer xs u in read rs (answer (ys rs) u)=true <-> total h k u.

Definition path u := xs++ys (answer xs u).
Definition eval u := read (answer xs u) (answer (ys (answer xs u)) u).

Lemma different u v : eval u<>eval v -> answer (path u) u<>answer (path u) v.
Proof.
  intros diff equal. unfold path,answer in equal. rewrite !map_app in equal.
  apply joined in equal as [first second];[|now rewrite !length_map].
  apply diff. unfold eval,answer. now rewrite <-first,second.
Qed.

Lemma covers : ordinary h k (path (wall h k)).
Proof.
  destruct (@RidgeWitness.classify h k _ pos (or_introl eq_refl)) as [no [_ yes]].
  intros t label equal.
  apply (@different (wall h k) (fixup h k t));[|now symmetry].
  intro same. apply no. apply (@ok _ (wall_ok h k) ltac:(rewrite wall_depth;lia)).
  change (eval (wall h k)=true). rewrite same.
  apply (@ok _ (fixup_ok h k t) ltac:(rewrite fixup_depth;lia)). now apply yes.
Qed.

Lemma common : 0<k -> exists t, In t (tickets h k) /\ ordinary h k (path (fixup h k t)).
Proof.
  intro live. destruct (in_dec (list_eq_dec Nat.eq_dec) (answer xs (wall h k))
    (map (fun t=>answer xs (fixup h k t)) (tickets h k))) as [found|away].
  - apply in_map_iff in found as [t [eq label]]. exists t. split;[exact label|].
    unfold path. rewrite eq. apply covers.
  - assert (nonempty:0<length (tickets h k)).
    { rewrite MarkerCount.count. pose proof (proj1 (@DepthTotal.room h k pos)).
      unfold MarkerSplit.charge in *. lia. }
    destruct (tickets h k) as [|t ts] eqn:shape;[inversion nonempty|].
    exists t. split;[now left|]. intros s mem same. apply away.
    apply in_map_iff. exists s. rewrite <-shape. split;[|exact mem].
    unfold answer,path in same. rewrite !map_app in same.
    apply joined in same as [first _];[assumption|now rewrite !length_map].
Qed.

Theorem forced : 0<k -> forall p,In p xs -> full h p ->
  nth (h+k) p 0<=val p (wall h k) ->
  exists t,In t (tickets h k) /\ amount h k+3<=length (path (fixup h k t)).
Proof.
  intros live p mem fp low. destruct (common live) as [t [label all]].
  exists t. split;[exact label|].
  assert (yes:eval (fixup h k t)=true).
  { apply (@ok _ (fixup_ok h k t) ltac:(rewrite fixup_depth;lia)).
    exact (proj2 (proj2 (@RidgeWitness.classify h k _ pos (or_introl eq_refl))) t label). }
  apply (@pack h k _ t p pos label all (in_or_app _ _ _ (or_introl mem)) fp low).
  - apply different. intro eq. apply (@PhaseBlock.no h k t).
    apply (@ok _ (PhaseBlock.scoped h k t) ltac:(rewrite PhaseBlock.price;lia)).
    exact (eq_trans (eq_sym eq) yes).
  - apply different. intro eq.
    apply (@GuardRaise.fails h k _ _ (or_introl eq_refl) (fixup_ok h k t)).
    apply (@ok _ (GuardRaise.scoped (fixup_ok h k t))
      ltac:(unfold GuardRaise.shift;cbn [depth];rewrite fixup_depth;lia)).
    exact (eq_trans (eq_sym eq) yes).
Qed.

Theorem price n : 0<k -> In (GuardLimit.point h) xs ->
  (forall rs,length xs+length (ys rs)<=n) -> amount h k+3<=n.
Proof.
  intros live mem room.
  destruct (@forced live _ mem (GuardLimit.full_unit h)
    ltac:(rewrite GuardLimit.point_eq,nth_overflow;[lia|rewrite repeat_length;lia]))
    as [t [_ lower]].
  unfold path in lower. rewrite length_app in lower. eapply Nat.le_trans;[exact lower|apply room].
Qed.
End Two.

Print Assumptions omit.
Print Assumptions sep.
Print Assumptions pack.
Print Assumptions joined.
Print Assumptions different.
Print Assumptions covers.
Print Assumptions common.
Print Assumptions forced.
Print Assumptions price.
