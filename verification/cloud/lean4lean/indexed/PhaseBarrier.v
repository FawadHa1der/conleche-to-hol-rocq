(** A proper prefix of an optimal deep protocol cannot contain
    both the marker price and a positive delayed marker reading.
    No height bound or restriction on the continuation is needed. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel.
From Joint Require Import SharedLevel HiddenModel HiddenCount WindowCount
  SupportWeight MarkerCount RidgeWorld RidgeWitness SignalRoute.
From Joint Require GuardLimit GuardSignal MarkerSplit GuardDrop GuardBudget DepthTotal
  RidgeLower PhaseSerial MarkerWorld.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.
Local Abbreviation amount := MarkerSplit.charge.
Local Abbreviation full h x := (code h x=repeat true h).

Lemma retained n (a:machine n) u x :
  In x (GuardBudget.probes a u) -> In x (transcript a u).
Proof.
  induction a as [b|n xs next ih];[auto|].
  cbn [GuardBudget.probes transcript]. destruct (val xs u=?0);[intro mem;right;exact mem|].
  destruct n; cbn [In];[tauto|]. intros [eq|later];[auto|right;apply ih;exact later].
Qed.

Lemma prefix n xs f u x : length xs<n -> In x xs -> 0<val x u ->
  In x (GuardBudget.probes (PhaseSerial.stage n xs f) u).
Proof.
  revert xs f. induction n as [|n ih];intros [|y ys] f len mem pos;
    cbn [In length] in *;try contradiction;try lia.
  destruct n;[lia|]. cbn [PhaseSerial.stage GuardBudget.probes].
  destruct (Nat.eqb_spec (val y u) 0) as [zero|nonzero].
  - destruct mem as [<-|later];[lia|]. apply retained;exact (ih ys (fun i rs=>f i (val y u::rs)) ltac:(lia) later pos).
  - cbn [In]. destruct mem as [same|later];[auto|]. right. exact (ih ys (fun i rs=>f i (val y u::rs)) ltac:(lia) later pos).
Qed.

Lemma lit_full h k x : 0<h -> full h x -> 0<val x (wall h k).
Proof.
  intros pos on. rewrite wall_value by exact pos.
  pose proof (proj2 (proj1 (SupportWeight.signal h x VLZero) on) pos).
  pose proof (GuardDrop.covers h x). unfold MarkerWorld.base. cbn [vlevel_eval]. lia.
Qed.

Lemma unique h k D n (a:machine n) x y :
  0<h -> S (width h k)<=D -> n<=amount h k+2 -> DepthTotal.bounded h k D a ->
  In x (GuardBudget.probes a (wall h k)) -> full h x ->
  In y (GuardBudget.probes a (wall h k)) -> full h y -> x=y.
Proof.
  intros pos deep optimal ok mx fx my fy.
  destruct (list_eq_dec Nat.eq_dec x y) as [eq|ne];[assumption|].
  exfalso. pose proof (GuardBudget.size a (wall h k)) as len.
  destruct (@RidgeWitness.classify h k _ pos (or_introl eq_refl)) as [_ [_ yes]].
  assert (all:forall t, In t (tickets h k) -> exists z,
      In z (GuardBudget.probes a (wall h k)) /\ MarkerModel.sees h k t z).
  { intros t label.
    destruct (@RidgeLower.needed h k D n a _ pos deep (or_introl eq_refl) ok _
      (fixup_ok h k t) ltac:(rewrite fixup_depth;lia)
      (@under h k t pos) (fun z=>@live h k t z pos) (yes t label)) as [z [mem diff]].
    exists z. split;[assumption|now apply changes]. }
  apply in_split in mx as [l [r eq]]. rewrite eq in len,my,all.
  assert (lower:S (amount h k)<=length (l++r)).
  { apply RidgeLower.extra.
    - exists y. split;[|assumption].
      rewrite in_app_iff in my |- *. cbn [In] in my. tauto.
    - intros t mem. destruct (all _ mem) as [z [in_z seen]]. exists z. split;[|assumption].
      rewrite in_app_iff in in_z |- *. cbn [In] in in_z.
      destruct in_z as [a'|[<-|b']];[auto| |auto]. exfalso. exact (GuardDrop.missing mem seen fx). }
  rewrite length_app in len,lower. cbn [length] in len. lia.
Qed.

Theorem barrier h k D n xs f q :
  0<h -> S (width h k)<=D -> n<=amount h k+2 -> length xs<n ->
  0<q -> In (GuardLimit.point h) xs -> In (line h k k q) xs ->
  ~ DepthTotal.bounded h k D (PhaseSerial.stage n xs f).
Proof.
  intros pos deep optimal len live_q price delay ok.
  assert (on:full h (line h k k q)).
  { apply GuardLimit.full. intros i lt. rewrite last,GuardSignal.blocks.
    rewrite (proj2 (Nat.ltb_lt _ _) lt). lia. }
  pose proof (@unique h k D n _ _ _ pos deep optimal ok
    (@prefix n xs f (wall h k) _ len price (@lit_full h k _ pos (GuardLimit.full_unit h)))
    (GuardLimit.full_unit h)
    (@prefix n xs f (wall h k) _ len delay (@lit_full h k _ pos on)) on) as eq.
  pose proof (endpt h k k q) as sig. rewrite <-eq,GuardLimit.point_eq,nth_overflow in sig;
    [lia|rewrite repeat_length;lia].
Qed.

Print Assumptions retained.
Print Assumptions prefix.
Print Assumptions lit_full.
Print Assumptions unique.
Print Assumptions barrier.
