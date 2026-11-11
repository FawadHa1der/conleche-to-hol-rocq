(** Root and active-frame lookup inversions, and semantic removal of all
    active nested slots for the source's cached/root-frame branch. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockPositivity
  HoleMono FlatPosMono NestedHoleRelation.
Import ListNotations.
Unset Implicit Arguments.
Module NestedRootRestriction.
Import BlockPositivity.
Theorem root:forall ctx prog i,ctxNumParams ctx<=i->i<hiAt ctx 0->
  nestHoleAt ctx prog i=Some(mkNestHole(mkNestKey(nth(i-ctxNumParams ctx)(ctxNames ctx)NAnon)
    (map LParam(ctxLps ctx))(ctxParams ctx))(ctxNumParams ctx)).
Proof.
  intros ctx prog i lower upper;unfold nestHoleAt.
  assert(test:(ctxNumParams ctx<=?i)=true)by(apply Nat.leb_le;exact lower);rewrite test.
  rewrite nth_error_app1 by(unfold rootHoles;rewrite length_map;unfold hiAt in upper;lia).
  unfold rootHoles;rewrite nth_error_map,nth_error_nth' with(d:=NAnon)by(unfold hiAt in upper;lia);reflexivity.
Qed.
Theorem active:forall ctx prog i key,hiAt ctx 0<=i->
  nth_error(rev prog)(i-hiAt ctx 0)=Some key->nestHoleAt ctx prog i=Some key.
Proof.
  intros ctx prog i key lower found;unfold nestHoleAt.
  assert(test:(ctxNumParams ctx<=?i)=true)by(apply Nat.leb_le;unfold hiAt in lower;lia);rewrite test.
  rewrite nth_error_app2 by(unfold rootHoles;rewrite length_map;unfold hiAt in lower;lia).
  unfold rootHoles;rewrite length_map;replace(i-ctxNumParams ctx-length(ctxNames ctx))with(i-hiAt ctx 0)by(unfold hiAt;lia);exact found.
Qed.
Theorem retained:forall ctx prog i key,nestHoleAt ctx[]i=Some key->nestHoleAt ctx prog i=Some key.
Proof.
  intros ctx prog i key found;pose proof(FlatPositivityMono.nestHoleAt_bounds ctx[]i key found)as[lower upper].
  pose proof(root ctx[]i lower upper)as zero;rewrite found in zero;inversion zero;subst key;apply root;assumption.
Qed.
Section Frames.
Context{V:Type}{ST:SetTheory V}.
Theorem reset:forall ctx prog d(r:@HoleMonotonicity.FrameRel V),hiAt ctx 0<=d->
  FlatPositivityMono.HoleFrame ctx prog d r->
  FlatPositivityMono.HoleFrame ctx[](hiAt ctx 0)(NestedHoleRelation.drop(d-hiAt ctx 0)r).
Proof.
  intros ctx prog d r depth[agree order];split.
  - intros s s'[rho[rho'[related[-> ->]]]]i outside.
    apply(agree rho rho' related(i+(d-hiAt ctx 0)));intro inside;apply outside.
    unfold HoleMonotonicity.closedHoles,hiAt in *;cbn[length]in *;lia.
  - intros i key found rho rho'[a[b[related[-> ->]]]]xs count.
    pose proof(FlatPositivityMono.nestHoleAt_bounds ctx[]i key found)as[lower upper].
    cbn[length]in upper.
    replace(hiAt ctx 0-1-i+(d-hiAt ctx 0))with(d-1-i)by lia.
    exact(order i key(retained ctx prog i key found)a b related xs count).
Qed.
End Frames.
End NestedRootRestriction.
Print Assumptions NestedRootRestriction.reset.
