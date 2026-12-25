(** At one marker and two outside coordinates, any first-round
    probe with a positive marker must have no active outside
    coordinate and must delay the signal beyond both indicated
    prices. This uses the obstruction on the ridge wall. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel WindowCount SupportWeight WindowGuard
  RidgeWorld SignalRoute SparseGate.
From Joint Require GuardLimit GuardDrop RidgeGate MarkerSplit PhasePrice PeakStatic PeakMachine.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.
Local Abbreviation answer := PeakStatic.answer.

Definition allowed (x:list nat) :=
  nth 0 x 0=0 \/ (nth 1 x 0=0 /\ nth 2 x 0=0 /\ Nat.max 6 (nth 0 x 0+2)<nth 3 x 0).

Lemma delayed x : 0<nth 0 x 0 -> val x (wall 1 2)<nth 3 x 0 -> allowed x.
Proof.
  intros pos above. right.
  assert (off:val x (outside 1 2)=0).
  { pose proof (@peak_lower 4 x 3 ltac:(lia)).
    pose proof (GuardDrop.covers 4 x).
    unfold wall,make in above. cbn [vlevel_eval] in above.
    change (width 1 2) with 4 in above.
    unfold vlevel_imax_nat in above. destruct (val x (outside 1 2));lia. }
  pose proof (@outer_lower 1 2 x 0 ltac:(lia)) as y.
  pose proof (@outer_lower 1 2 x 1 ltac:(lia)) as z.
  change (1+0) with 1 in y. change (1+1) with 2 in z.
  split;[lia|]. split;[lia|].
  assert (full:code 1 x=repeat true 1).
  { apply GuardLimit.full. intros i lt. now replace i with 0 by lia. }
  pose proof (proj1 (proj1 (SupportWeight.signal 1 x (RidgeGate.raise_first 5)) full)) as high.
  rewrite RidgeGate.first_eval in high.
  unfold wall,make,RidgeGate.ridge in above. cbn [vlevel_eval] in above.
  change (S (width 1 2)) with 5 in above. lia.
Qed.

Theorem first D n (xs:list (list nat)) (ys:list nat->list (list nat))
  (read:list nat->list nat->bool) :
  6<=D -> n<=13 -> (forall rs,length xs+length (ys rs)<=n) ->
  (forall u,vlevel_wf (width 1 2) u -> depth u<=D ->
    let rs:=answer xs u in (read rs (answer (ys rs) u)=true <-> PeakMachine.total 1 2 u)) ->
  Forall allowed xs.
Proof.
  intros deep sharp room ok. apply Forall_forall. intros x mem.
  destruct (Nat.eq_dec (nth 0 x 0) 0) as [off|on];[now left|].
  apply delayed;[lia|]. destruct (lt_dec (val x (wall 1 2)) (nth 3 x 0)) as [late|early];[exact late|].
  assert (full:code 1 x=repeat true 1).
  { apply GuardLimit.full. intros i lt. replace i with 0 by lia. lia. }
  destruct (@PhasePrice.forced 1 2 D xs ys read ltac:(lia) ltac:(unfold width;lia)
    ok ltac:(lia) x mem full ltac:(change (1+2) with 3;lia)) as [t [_ high]].
  unfold PhasePrice.path in high. rewrite length_app in high.
  change (MarkerSplit.charge 1 2) with 11 in high.
  specialize (room (answer xs (RidgeWorld.fixup 1 2 t))). lia.
Qed.

Print Assumptions delayed.
Print Assumptions first.
