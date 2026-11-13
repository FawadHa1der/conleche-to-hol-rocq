(** At the actual computed source valuation, retained field typing and
    syntactic progressive scopes suffice for the complete field-call law. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono FlatTeleAcc NestedPosDeriv SourcePosTree
  SourceFrame SourceFramedReading SourceNodeValuation NestedFieldLeaf CallSubstitutionSyntax
  SourceCallImages SourceTrueCallFrame CallWalkSemantics SourceFieldCallCore.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTrueFieldCall.
Import BlockInstallation BlockPositivity NestedPositivity OpenTyping FlatPositivityMono CallSubstitutionSyntax.
Section Calls.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ctx:NestCtx)(phi:Name->nat)(base:nat->V)(xs:list V).
Local Abbreviation cv:=(em_cval model).
Hypothesis parameters:Forall(Scoped(ctxNumParams ctx))(ctxParams ctx).
Theorem retained:forall prog,SourceCallImages.Progressive ctx prog->
  let sigma:=SourceNodeValuation.trueVal C M H cv env phi ctx base xs prog in
  forall i rp fvs fs nf ds leaf ws,
  length xs=rp->ctxNumParams ctx<=rp->length fs=length fvs->i<=length fvs->
  (forall j,j<length fvs->exists ty,nth_error fvs j=Some(EFVar(rp+j)ty))->
  NestedFieldLeaf.Path ctx prog(hiAt ctx(length prog)+i)nf ds leaf->
  Scoped(hiAt ctx(length prog)+i+length ds)leaf->length ds=length ws->
  (forall j a w,nth_error ds j=Some a->nth_error ws j=Some w->
    ErasedEq w(substFvars(hiAt ctx(length prog)+i)(rp+length fvs)(callSubst ctx prog fvs)a))->
  TypeAt cv env phi(HoleMonotonicity.consList(firstn i fs)sigma)(hiAt ctx(length prog)+i)nf->
  nth i fs(P.pt C M) ∈ˢ interp cv env phi(HoleMonotonicity.consList(firstn i fs)sigma)(readAt(hiAt ctx(length prog)+i)nf)->
  SourceFieldCallCore.Result C M H env model ctx phi base xs prog i rp fvs fs sigma leaf ws.
Proof.
  intros prog progressive sigma i rp fvs fs nf ds leaf ws prefix params count before vars path leaf_scope size tied typed element ys fitted.
  apply(CallWalkSemantics.walked C M H cv env phi ctx prog(hiAt ctx(length prog)+i)(rp+length fvs)
    nf ds leaf ws(callSubst ctx prog fvs)path leaf_scope ltac:(lia)).
  - exact(SourceCallImages.actual ctx prog rp fvs i parameters progressive params before vars).
  - exact size.
  - exact tied.
  - exact(SourceTrueCallFrame.checked C M H cv env ctx phi base xs prog i rp fvs fs prefix params count before vars).
  - exact typed.
  - exact element.
  - exact fitted.
Qed.
End Calls.
End SourceTrueFieldCall.
Print Assumptions SourceTrueFieldCall.retained.
