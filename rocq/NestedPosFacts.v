(** Executed group collection and exact root/frame hole coordinates for
    the full positivity derivation. Existing flat runs embed in the same
    judgment, with the actual root parameter and arity invariant visible. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity
  FlatPosDeriv FlatPosMono NestedPosDeriv.
Import ListNotations.
Unset Implicit Arguments.
Module NestedPosFacts.
Import BlockInstallation BlockPositivity.
Module NP:=NestedPositivity.
Theorem group_run:forall ctx names np cs,nestGroupCtors ctx np names=ret cs->NP.groupCtors ctx np names=Some cs.
Proof.
  intros ctx names;induction names as[|name names ih];intros np cs run;[inversion run;reflexivity|].
  cbn[nestGroupCtors]in run;apply bind_ok in run as[[n ctors][lookup run]];apply unwrap_ok in lookup.
  apply bind_ok in run as[[][guarded run]];apply guard_ok in guarded as[guarded _].
  apply bind_ok in run as[rest[tail run]];inversion run;subst cs.
  cbn[NP.groupCtors];rewrite lookup;cbn[fst snd]in guarded;rewrite guarded,(ih np rest tail);reflexivity.
Qed.
Theorem root:forall ctx prog i h,nestHoleAt ctx prog i=Some h->i<hiAt ctx 0->
  h=mkNestHole(mkNestKey(nth(i-ctxNumParams ctx)(ctxNames ctx)NAnon)
    (map LParam(ctxLps ctx))(ctxParams ctx))(ctxNumParams ctx).
Proof.
  intros ctx prog i h found below.
  pose proof(FlatPositivityMono.nestHoleAt_bounds ctx prog i h found)as[lo hi].
  assert(test:(ctxNumParams ctx<=?i)=true)by(apply Nat.leb_le;exact lo).
  unfold nestHoleAt in found;rewrite test in found.
  assert(bound:i-ctxNumParams ctx<length(ctxNames ctx))by(unfold hiAt in below;lia).
  rewrite nth_error_app1 in found by(unfold rootHoles;rewrite length_map;exact bound).
  unfold rootHoles in found;rewrite nth_error_map in found.
  assert(item:nth_error(ctxNames ctx)(i-ctxNumParams ctx)=Some(nth(i-ctxNumParams ctx)(ctxNames ctx)NAnon))
    by(apply nth_error_nth';exact bound).
  rewrite item in found;inversion found;reflexivity.
Qed.
Theorem frame:forall ctx prog i h,nestHoleAt ctx prog i=Some h->hiAt ctx 0<=i->
  nth_error(rev prog)(i-hiAt ctx 0)=Some h.
Proof.
  intros ctx prog i h found above.
  pose proof(FlatPositivityMono.nestHoleAt_bounds ctx prog i h found)as[lo hi].
  assert(test:(ctxNumParams ctx<=?i)=true)by(apply Nat.leb_le;exact lo).
  unfold nestHoleAt in found;rewrite test in found.
  rewrite nth_error_app2 in found by(unfold rootHoles;rewrite length_map;unfold hiAt in above;lia).
  unfold rootHoles in found;rewrite length_map in found.
  replace(i-ctxNumParams ctx-length(ctxNames ctx))with(i-hiAt ctx 0)in found by(unfold hiAt;lia);exact found.
Qed.
Theorem flat:forall ops env ctx prog dep kb e kind nf,
  NP.RootOk ctx->FlatPositivity.FlatD ops env ctx prog dep kb e kind nf->
  NP.PosD ops env ctx(NP.field prog dep kb e kind nf)[].
Proof.
  intros ops env ctx prog dep kb e kind nf rootok deriv;induction deriv.
  - apply NP.pos_const with(w:=w);assumption.
  - eapply NP.pos_pi;[exact H|exact H0|exact H1|exact IHderiv].
  - destruct rootok as[params[canonical arity]].
    pose proof(FlatPositivityMono.nestHoleAt_bounds ctx prog i h H2)as[lo hi].
    pose proof(root ctx prog i h H2 H5)as equal;subst h.
    eapply NP.pos_hole;[exact H|exact H0|exact H1|exact lo|exact H5| |].
    + cbn[holeKey keyName keyArgs]in H4;rewrite params in H4.
      rewrite arity in H4 by(unfold hiAt in H5;lia);lia.
    + intros x member;rewrite forallb_forall in H3;specialize(H3 x member);apply negb_true_iff in H3;exact H3.
Qed.
End NestedPosFacts.
Print Assumptions NestedPosFacts.flat.
