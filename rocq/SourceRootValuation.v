(** The root read-back valuation consists exactly of the fitted parameter
    prefix followed by the actual named former applications. Extra
    motive/minor values in the source prefix do not affect these readings. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity OpenTyping
  HoleMono FlatFieldTelescope SourceFrame SourceSpines SourceHoleSatisfaction SourceNodeReadback SourceNodeValuation.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRootValuation.
Import BlockPositivity OpenTyping.
Section Root.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ctx:NestCtx)(base:nat->V)(xs:list V).
Definition parameters:=HoleMonotonicity.consList(firstn(ctxNumParams ctx)xs)base.
Definition former n:=interp cval env phi parameters(readAt(ctxNumParams ctx)
  (mkAppN(EConst n(map LParam(ctxLps ctx)))(ctxParams ctx))).
Theorem prefix_read:forall e,ctxNumParams ctx<=length xs->SourceFrame.Frame(ctxNumParams ctx)e->
  interp cval env phi(HoleMonotonicity.consList xs base)(readAt(length xs)e)=
    interp cval env phi parameters(readAt(ctxNumParams ctx)e).
Proof.
  intros e count framed.
  assert(values:HoleMonotonicity.consList xs base=
    HoleMonotonicity.consList(skipn(ctxNumParams ctx)xs)parameters).
  { unfold parameters;rewrite FlatFieldTelescope.consList_append,firstn_skipn;reflexivity. }
  rewrite values;replace(length xs)with(ctxNumParams ctx+length(skipn(ctxNumParams ctx)xs))at 1
    by(rewrite length_skipn;lia).
  apply SourceHoleSatisfaction.lift_read;exact framed.
Qed.
Theorem hole:forall j,ctxNumParams ctx<=length xs->j<length(ctxNames ctx)->
  Forall(SourceFrame.Frame(ctxNumParams ctx))(ctxParams ctx)->
  SourceNodeValuation.imageValue C M H cval env phi ctx base xs[](ctxNumParams ctx+j)=
    former(nth j(ctxNames ctx)NAnon).
Proof.
  intros j count bound frames;unfold SourceNodeValuation.imageValue,SourceNodeReadback.image.
  assert(low:(ctxNumParams ctx+j<?ctxNumParams ctx)=false)by(apply Nat.ltb_ge;lia).
  rewrite low;cbn[nestHoleImg].
  assert(ge:(ctxNumParams ctx<=?ctxNumParams ctx+j)=true)by(apply Nat.leb_le;lia).
  assert(lt:(ctxNumParams ctx+j<?hiAt ctx 0)=true)by(apply Nat.ltb_lt;unfold hiAt;lia).
  rewrite ge,lt;cbn[andb];replace(ctxNumParams ctx+j-ctxNumParams ctx)with j by lia.
  unfold former;apply prefix_read;[exact count|].
  apply SourceSpines.frame;split;[unfold SourceFrame.Frame,SourceFrame.WScoped,SourceFrame.LeavesBounded;cbn;tauto|exact frames].
Qed.
Theorem holes:ctxNumParams ctx<=length xs->Forall(SourceFrame.Frame(ctxNumParams ctx))(ctxParams ctx)->
  SourceNodeValuation.holeValues C M H cval env phi ctx base xs[]=map former(ctxNames ctx).
Proof.
  intros count frames;unfold SourceNodeValuation.holeValues.
  replace(hiAt ctx(length[])-ctxNumParams ctx)with(length(ctxNames ctx))by(unfold hiAt;cbn;lia).
  apply nth_error_ext;intro j;rewrite !nth_error_map,nth_error_seq.
  destruct(j<?length(ctxNames ctx))eqn:bound.
  - apply Nat.ltb_lt in bound.
    pose proof(nth_error_nth'(ctxNames ctx)NAnon bound)as found;rewrite found;cbn[option_map].
    rewrite Nat.add_0_l,hole by assumption;reflexivity.
  - apply Nat.ltb_ge in bound.
    assert(absent:nth_error(ctxNames ctx)j=None)by(apply nth_error_None;exact bound).
    rewrite absent;reflexivity.
Qed.
Theorem value:ctxNumParams ctx<=length xs->Forall(SourceFrame.Frame(ctxNumParams ctx))(ctxParams ctx)->
  SourceNodeValuation.trueVal C M H cval env phi ctx base xs[]=
    HoleMonotonicity.consList(map former(ctxNames ctx))parameters.
Proof.
  intros count frames;unfold SourceNodeValuation.trueVal,SourceNodeValuation.values;rewrite holes by assumption.
  unfold parameters;rewrite FlatFieldTelescope.consList_append;reflexivity.
Qed.
End Root.
End SourceRootValuation.
Print Assumptions SourceRootValuation.value.
