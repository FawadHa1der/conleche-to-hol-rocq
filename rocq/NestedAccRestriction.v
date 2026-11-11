(** Accessibility relations at actual key prefixes, including the cached
    branch's reset to the root. Admissible occurrences are lifted back to
    the caller's coordinates, preserving their actual held values. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockPositivity SpineModel HoleMono HoleAcc FlatPosMono FlatPosAcc NestedHolePositions
  NestedHoleRelation NestedRootRestriction NestedComparableRelation.
Import ListNotations.
Unset Implicit Arguments.
Module NestedAccRestriction.
Import BlockPositivity.
Lemma retained:forall ctx prog active,active=prog\/active=[]->forall i key,
  nestHoleAt ctx active i=Some key->nestHoleAt ctx prog i=Some key.
Proof. intros ctx prog active[-> | ->]i key found;[exact found|apply NestedRootRestriction.retained;exact found]. Qed.
Section Frames.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Theorem frame:forall ctx prog active d q(r:@HoleMonotonicity.FrameRel V),
  active=prog\/active=[]->hiAt ctx(length prog)<=d->
  FlatPositivityAcc.AccHoleFrame ctx prog d q r->
  FlatPositivityAcc.AccHoleFrame ctx active(hiAt ctx(length active))
    (NestedHolePositions.Q ctx active(hiAt ctx(length active)))
    (NestedHoleRelation.drop(d-hiAt ctx(length active))r).
Proof.
  intros ctx prog active d q r reset depth[agree admissible];split.
  - intros s s'[rho[rho'[related[-> ->]]]]i outside.
    assert(prefix:hiAt ctx(length active)<=d)by(destruct reset as[-> | ->];unfold hiAt in *;cbn[length];lia).
    apply(agree rho rho' related(i+(d-hiAt ctx(length active))));intro inside;apply outside.
    unfold HoleMonotonicity.closedHoles in *;lia.
  - intros i key found;pose proof(FlatPositivityMono.nestHoleAt_bounds ctx active i key found)as[lower upper].
    exists i,key;repeat split;assumption||reflexivity.
Qed.
Theorem symmetric:forall n(r:@HoleMonotonicity.FrameRel V),NestedComparableRelation.Symmetric r->
  NestedComparableRelation.Symmetric(NestedHoleRelation.drop n r).
Proof. intros n r flip s s'[rho[rho'[rel[-> ->]]]];exists rho',rho;split;[apply flip;exact rel|auto]. Qed.
Theorem left:forall n(r:@HoleMonotonicity.FrameRel V),NestedComparableRelation.LeftReflexive r->
  NestedComparableRelation.LeftReflexive(NestedHoleRelation.drop n r).
Proof. intros n r self s s'[rho[rho'[rel[-> ->]]]];exists rho,rho;split;[exact(self rho rho' rel)|auto]. Qed.
Theorem admissible:forall ctx prog active d q(r:@HoleMonotonicity.FrameRel V),
  active=prog\/active=[]->hiAt ctx(length prog)<=d->
  FlatPositivityAcc.AccHoleFrame ctx prog d q r->forall i n,
  NestedHolePositions.Q ctx active(hiAt ctx(length active))i n->q(i+(d-hiAt ctx(length active)))n.
Proof.
  intros ctx prog active d q r reset depth frame i n[j[key[found[bound[-> ->]]]]].
  assert(prefix:hiAt ctx(length active)<=d)by(destruct reset as[-> | ->];unfold hiAt in *;cbn[length];lia).
  replace(hiAt ctx(length active)-1-j+(d-hiAt ctx(length active)))with(d-1-j)by lia.
  exact(proj2 frame j key(retained ctx prog active reset j key found)).
Qed.
Theorem point_free:forall ctx prog active d q(r:@HoleMonotonicity.FrameRel V),
  active=prog\/active=[]->hiAt ctx(length prog)<=d->
  FlatPositivityAcc.AccHoleFrame ctx prog d q r->HoleAccessibility.PtFreeOn C M H q r->
  HoleAccessibility.PtFreeOn C M H(NestedHolePositions.Q ctx active(hiAt ctx(length active)))
    (NestedHoleRelation.drop(d-hiAt ctx(length active))r).
Proof.
  intros ctx prog active d q r reset depth frame free s s0[rho[rho0[rel[-> ->]]]]i xs allowed member.
  exact(free rho rho0 rel(i+(d-hiAt ctx(length active)))xs
    (admissible ctx prog active d q r reset depth frame i(length xs)allowed)member).
Qed.
Definition raise(n:nat)(o:@HoleAccessibility.Occ V):@HoleAccessibility.Occ V:=(fst o+n,snd o).
Theorem holds:forall n rho o,HoleAccessibility.Holds C M H(fun i=>rho(i+n))o<->
  HoleAccessibility.Holds C M H rho(raise n o).
Proof. intros n rho[i[vs x]];reflexivity. Qed.
Theorem raise_admissible:forall ctx prog active d q(r:@HoleMonotonicity.FrameRel V),
  active=prog\/active=[]->hiAt ctx(length prog)<=d->
  FlatPositivityAcc.AccHoleFrame ctx prog d q r->forall o,
  HoleAccessibility.Adm(NestedHolePositions.Q ctx active(hiAt ctx(length active)))o->
  HoleAccessibility.Adm q(raise(d-hiAt ctx(length active))o).
Proof. intros ctx prog active d q r reset depth frame[i[vs x]]allowed;exact(admissible ctx prog active d q r reset depth frame i(length vs)allowed). Qed.
End Frames.
End NestedAccRestriction.
Print Assumptions NestedAccRestriction.point_free.
