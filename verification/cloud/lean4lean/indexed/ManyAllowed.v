(** With a tight two-round budget, a first query that uses the
    marker must suppress every outside coordinate. Its signal
    must also exceed the higher cut. These two consequences of
    the ridge obstruction suffice for both orientations. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel WindowCount SupportWeight WindowGuard
  RidgeWorld SignalRoute SparseGate.
From Joint Require GuardLimit GuardDrop RidgeGate MarkerSplit PhasePrice PeakStatic PeakMachine.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.
Local Abbreviation answer := PeakStatic.answer.
Local Abbreviation c k := (S (S (width 1 k))).
Local Abbreviation amount := MarkerSplit.charge.

Definition allowed k (x:list nat) :=
  nth 0 x 0=0 \/ (val x (outside 1 k)=0 /\ c k<nth (1+k) x 0).

Lemma delayed k x : 0<nth 0 x 0 -> val x (wall 1 k)<nth (1+k) x 0 -> allowed k x.
Proof.
  intros pos above. right. split.
  - pose proof (@peak_lower (width 1 k) x (1+k) ltac:(unfold width;lia)).
    pose proof (GuardDrop.covers (width 1 k) x).
    unfold wall,make in above. cbn [vlevel_eval] in above.
    unfold vlevel_imax_nat in above. destruct (val x (outside 1 k));lia.
  - assert (full:code 1 x=repeat true 1).
    { apply GuardLimit.full. intros i lt. now replace i with 0 by lia. }
    pose proof (proj1 (proj1 (SupportWeight.signal 1 x
      (RidgeGate.raise_first (S (width 1 k)))) full)) as high.
    rewrite RidgeGate.first_eval in high.
    unfold wall,make,RidgeGate.ridge in above. cbn [vlevel_eval] in above. lia.
Qed.

Theorem first k D n (xs:list (list nat)) (ys:list nat->list (list nat))
  (read:list nat->list nat->bool) :
  2<=k -> c k<=D -> n<=amount 1 k+2 -> (forall rs,length xs+length (ys rs)<=n) ->
  (forall u,vlevel_wf (width 1 k) u -> depth u<=D ->
    let rs:=answer xs u in (read rs (answer (ys rs) u)=true <-> PeakMachine.total 1 k u)) ->
  Forall (allowed k) xs.
Proof.
  intros many deep sharp room ok. apply Forall_forall. intros x mem.
  destruct (Nat.eq_dec (nth 0 x 0) 0) as [off|on];[now left|].
  apply delayed;[lia|].
  destruct (lt_dec (val x (wall 1 k)) (nth (1+k) x 0)) as [late|early];[exact late|].
  assert (full:code 1 x=repeat true 1).
  { apply GuardLimit.full. intros i lt. replace i with 0 by lia. lia. }
  destruct (@PhasePrice.forced 1 k D xs ys read ltac:(lia) ltac:(lia)
    ok ltac:(lia) x mem full ltac:(lia)) as [t [_ high]].
  unfold PhasePrice.path in high. rewrite length_app in high.
  specialize (room (answer xs (RidgeWorld.fixup 1 k t))). lia.
Qed.

Print Assumptions delayed.
Print Assumptions first.
