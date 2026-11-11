(** The actual constructor result-index guard gives equality under a
    shared field payload. Only the hole positions may differ between the
    two frames; no semantic application injectivity is used. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockPositivity OpenTyping SourceFrame
  HoleMono FlatPosMono CtorReturn.
Import ListNotations.
Unset Implicit Arguments.
Module NestedResultAgreement.
Import BlockPositivity OpenTyping.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem arguments:forall d lo hi nf names res,
  SourceFrame.Frame(d+nf)res->
  forallb(fun e=>negb(nestOcc names lo hi e))(getAppArgs res)=true->
  forall rho rho',HoleMonotonicity.AgreeOff(HoleMonotonicity.closedHoles d lo hi)rho rho'->
  forall xs,length xs=nf->
  map(fun e=>interp cval env phi(HoleMonotonicity.consList xs rho)(readAt(d+nf)e))(getAppArgs res)=
  map(fun e=>interp cval env phi(HoleMonotonicity.consList xs rho')(readAt(d+nf)e))(getAppArgs res).
Proof.
  intros d lo hi nf names res[scope[bound leaves]]guard rho rho' agree xs count;apply map_ext_in;intros e inside.
  assert(scoped:FlatPositivityMono.Scoped(d+nf)res)by(split;[apply SourceFrame.wscoped_range;exact scope|exact bound]).
  pose proof(proj1(Forall_forall _ _)(FlatPositivityMono.appArgs_scoped _ _ scoped)e inside)as[range zero].
  apply forallb_forall with(x:=e)in guard;[apply negb_true_iff in guard|exact inside].
  apply(HoleMonotonicity.interp_noBVar cval env phi _ (HoleMonotonicity.closedHoles(d+nf)lo hi));
    [exact(HoleMonotonicity.readAt_noBVar e names lo hi(d+nf)range zero guard)|].
  intros i outside;destruct(Nat.lt_ge_cases i(length xs))as[lower|higher].
  - apply ConstructorReturnReading.consList_low;exact lower.
  - rewrite!ConstructorReturnReading.consList_high by exact higher;apply agree.
    intro hole;apply outside;unfold HoleMonotonicity.closedHoles in *;lia.
Qed.
End Reading.
End NestedResultAgreement.
Print Assumptions NestedResultAgreement.arguments.
