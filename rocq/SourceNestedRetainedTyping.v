(** The retained telescope of the full nested derivation is a source
    framed type. Its domains and residual keep their original satisfied
    annotation contexts, even through dependent nested normalization. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosMono FlatTeleAcc U4Slots
  SourceFrame SourceContext SourceClaims SourceFramedReading ParameterContextBridge
  NestedOrdinaryReadings NestedPosDeriv NestedPosShape NestedRetainedFrames SourceNestedReading SourceNestedTelescope.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedRetainedTyping.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping NestedPositivity SourceFrame SourceContext FlatPositivityMono.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx).
Local Abbreviation cval:=(em_cval model).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Definition Denoted j:=match j with
  |tele prog base n j cur kinds fields res=>forall rho,SourceFramedReading.At env model phi rho(base+j)cur->
    WellDenoted cval env phi rho(InductiveBlocks.mkPis(FlatTelescopeAccessibility.readFields(base+j)fields)(readAt(base+j+n)res))/\
    IsTy(interp cval env phi rho(InductiveBlocks.mkPis(FlatTelescopeAccessibility.readFields(base+j)fields)(readAt(base+j+n)res)))
  |_=>True end.
Theorem denoted:forall j trees,PosD ops env ctx j trees->Denoted j.
Proof.
  intros j trees deriv;induction deriv;cbn[Denoted];try exact I.
  - intros rho reading;cbn[FlatTelescopeAccessibility.readFields InductiveBlocks.mkPis];rewrite Nat.add_0_r.
    exact(SourceFramedReading.at_type env model phi rho _ _ reading).
  - intros rho reading.
    destruct(SourceNestedReading.reading env model phi ops normal ctx _ _ deriv1 rho
      (SourceNestedTelescope.domain C M H env model phi rho(base+j)a b reading))as[[wd type]equal].
    cbn[FlatTelescopeAccessibility.readFields InductiveBlocks.mkPis];split;[|apply IsTy_piV].
    cbn[WellDenoted];split;[exact wd|split;[exact type|]].
    assert(body:forall x,x ∈ˢ interp cval env phi rho(readAt(base+j)nd)->
      WellDenoted cval env phi(push x rho)(InductiveBlocks.mkPis(FlatTelescopeAccessibility.readFields(S(base+j))nds)(readAt(base+j+S nf)res))/\
      IsTy(interp cval env phi(push x rho)(InductiveBlocks.mkPis(FlatTelescopeAccessibility.readFields(S(base+j))nds)(readAt(base+j+S nf)res)))).
    { intros x member;rewrite <-equal in member.
      replace(S(base+j))with(base+S j)by lia;replace(base+j+S nf)with(base+S j+nf)by lia.
      apply IHderiv2;replace(base+S j)with(S(base+j))by lia.
      exact(SourceFramedReading.at_open env model phi rho(base+j)a b x reading member). }
    split;intros x member;[exact(proj1(body x member))|exact(proj2(body x member))].
Qed.
Theorem retained:forall prog base n j cur kinds fields res trees,
  PosD ops env ctx(tele prog base n j cur kinds fields res)trees->forall rho,
  SourceFramedReading.At env model phi rho(base+j)cur->
  TypeAt cval env phi rho(base+j)(closeTelescope fields(base+j)res).
Proof.
  intros prog base n j cur kinds fields res trees deriv rho reading.
  pose proof(NestedPosShape.telescope ops env ctx(SourceNestedReading.normal_frame env model phi ops normal)_ _ deriv)as shape.
  destruct(shape(SourceNestedReading.at_frame env model phi rho _ _ reading))as[frames[result[count size]]].
  unfold TypeAt;rewrite(ConstructorU4Slots.closeN_telescope fields(base+j)res
    (NestedOrdinaryReadings.frames_scoped _ _ frames)ltac:(rewrite size;apply SourceFrame.wscoped_range;exact(proj1 result))),size.
  exact(denoted _ _ deriv rho reading).
Qed.
Theorem framed:forall prog base n j cur kinds fields res trees,
  PosD ops env ctx(tele prog base n j cur kinds fields res)trees->forall gamma,
  ParameterContextBridge.FramedType cval env phi gamma(base+j)cur->
  ParameterContextBridge.FramedType cval env phi gamma(base+j)(closeTelescope fields(base+j)res).
Proof.
  intros prog base n j cur kinds fields res trees deriv gamma[frame[context semantic]].
  assert(structural:forall d e out,opWhnf ops env d e=ret out->Frame d e->Frame d out/\LeavesSub out e).
  { intros d e out run framed;destruct(normal d e out run framed)as[result[leaves rest]];auto. }
  destruct(NestedRetainedFrames.derived ops env ctx structural _ _ deriv frame)as[retained_frame leaves].
  split;[exact retained_frame|split;[exact(ctx_sub cval env phi(base+j)gamma cur _ leaves context)|]].
  intros rho satisfied;destruct(semantic rho satisfied)as[graded typed];split.
  - exact(leaves_gr_sub cval env phi(base+j)cur _ rho leaves graded).
  - apply(retained prog base n j cur kinds fields res trees deriv rho);exists gamma;split;[exact(conj frame(conj context semantic))|exact satisfied].
Qed.
End Reading.
End SourceNestedRetainedTyping.
Print Assumptions SourceNestedRetainedTyping.framed.
