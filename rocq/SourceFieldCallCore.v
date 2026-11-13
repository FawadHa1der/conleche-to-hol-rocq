(** Actual admitted fieldCall_core: full source normalization, computed
    call images and the owner's admission predicate discharge the semantic
    walk premises. The syntax tie is supplied by the actual K53 path. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono FlatTeleAcc NestedPosDeriv SourcePosTree
  StoredLfpDatum SourceFrame SourceClaims SourceFramedReading SourceNestedReading SourceNodeAdmissible
  NestedFieldLeaf CallSubstitutionSyntax SourceAdmittedCallImages SourceAdmittedCallFrame CallWalkSemantics.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFieldCallCore.
Import BlockInstallation BlockPositivity NestedPositivity OpenTyping FlatPositivityMono CallSubstitutionSyntax.
Section Calls.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ctx:NestCtx)(own:StoredLfpDatum.Data V)(blocks:list(StoredLfpDatum.Data V))
  (ns:list PosTree)(phi:Name->nat)(base:nat->V)(xs:list V)(root:list Expr)(ops:CheckerOps).
Local Abbreviation cv:=(em_cval model).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Hypothesis frames:forall t,In t ns->Forall(SourceFrame.Frame(hiAt ctx(length(SourcePosTree.ancestor t))))(keyArgs(SourcePosTree.key t)).
Hypothesis parameters:Forall(Scoped(ctxNumParams ctx))(ctxParams ctx).
Definition Result(prog:list NestHole)(i rp:nat)(fvs:list Expr)(fs:list V)(sigma:nat->V)(leaf:Expr)(ws:list Expr):Prop:=
  forall ys,HoleMonotonicity.SpineFit cv env phi(HoleMonotonicity.consList(xs++fs)base)
    (FlatTelescopeAccessibility.readFields(rp+length fvs)ws)ys->
  length ys=length ws /\
  TypeAt cv env phi(HoleMonotonicity.consList ys(HoleMonotonicity.consList(firstn i fs)sigma))
    (hiAt ctx(length prog)+i+length ys)leaf /\
  SpineModel.apps(nth i fs(P.pt C M))ys ∈ˢ SpineModel.apps
    (interp cv env phi(HoleMonotonicity.consList ys(HoleMonotonicity.consList(firstn i fs)sigma))
      (readAt(hiAt ctx(length prog)+i+length ys)(getAppFn leaf)))
    (map(fun a=>interp cv env phi(HoleMonotonicity.consList ys(HoleMonotonicity.consList(firstn i fs)sigma))
      (readAt(hiAt ctx(length prog)+i+length ys)a))(getAppArgs leaf)) /\
  forall j a w,nth_error(getAppArgs leaf)j=Some a->
    nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))a=false->
    ErasedEq w(substFvars(hiAt ctx(length prog)+i)(rp+length fvs)(callSubst ctx prog fvs)a)->
    interp cv env phi(HoleMonotonicity.consList ys(HoleMonotonicity.consList(xs++fs)base))(readAt(rp+length fvs+length ys)w)=
    interp cv env phi(HoleMonotonicity.consList ys(HoleMonotonicity.consList(firstn i fs)sigma))(readAt(hiAt ctx(length prog)+i+length ys)a).
Theorem retained:forall owner G prog sigma,
  SourceNodeAdmissible.Val C M H cv env ctx own blocks ns phi base xs root owner G prog sigma->
  forall i rp fvs fs nf ds leaf ws,
  length xs=rp->ctxNumParams ctx<=rp->length fs=length fvs->i<=length fvs->
  (forall j,j<length fvs->exists ty,nth_error fvs j=Some(EFVar(rp+j)ty))->
  NestedFieldLeaf.Path ctx prog(hiAt ctx(length prog)+i)nf ds leaf->
  Scoped(hiAt ctx(length prog)+i+length ds)leaf->length ds=length ws->
  (forall j a w,nth_error ds j=Some a->nth_error ws j=Some w->
    ErasedEq w(substFvars(hiAt ctx(length prog)+i)(rp+length fvs)(callSubst ctx prog fvs)a))->
  TypeAt cv env phi(HoleMonotonicity.consList(firstn i fs)sigma)(hiAt ctx(length prog)+i)nf->
  nth i fs(P.pt C M) ∈ˢ interp cv env phi(HoleMonotonicity.consList(firstn i fs)sigma)(readAt(hiAt ctx(length prog)+i)nf)->
  Result prog i rp fvs fs sigma leaf ws.
Proof.
  intros owner G prog sigma accepted i rp fvs fs nf ds leaf ws prefix params count before vars path leaf_scope size tied typed element ys fitted.
  apply(CallWalkSemantics.walked C M H cv env phi ctx prog(hiAt ctx(length prog)+i)(rp+length fvs)
    nf ds leaf ws(callSubst ctx prog fvs)path leaf_scope ltac:(lia)).
  - exact(SourceAdmittedCallImages.checked C M H cv env ctx own blocks ns phi base xs root frames owner G prog sigma accepted parameters rp fvs i params before vars).
  - exact size.
  - exact tied.
  - exact(SourceAdmittedCallFrame.checked C M H cv env ctx own blocks ns phi base xs root owner G prog sigma accepted i rp fvs fs prefix params count before vars).
  - exact typed.
  - exact element.
  - exact fitted.
Qed.
Theorem checked:forall owner G prog sigma,
  SourceNodeAdmissible.Val C M H cv env ctx own blocks ns phi base xs root owner G prog sigma->
  forall i rp fvs fs e kind nf kb trees ds leaf ws,
  length xs=rp->ctxNumParams ctx<=rp->length fs=length fvs->i<=length fvs->
  (forall j,j<length fvs->exists ty,nth_error fvs j=Some(EFVar(rp+j)ty))->
  PosD ops env ctx(field prog(hiAt ctx(length prog)+i)kb e kind nf)trees->
  NestedFieldLeaf.Path ctx prog(hiAt ctx(length prog)+i)nf ds leaf->
  Scoped(hiAt ctx(length prog)+i+length ds)leaf->length ds=length ws->
  (forall j a w,nth_error ds j=Some a->nth_error ws j=Some w->
    ErasedEq w(substFvars(hiAt ctx(length prog)+i)(rp+length fvs)(callSubst ctx prog fvs)a))->
  SourceFramedReading.At env model phi(HoleMonotonicity.consList(firstn i fs)sigma)(hiAt ctx(length prog)+i)e->
  nth i fs(P.pt C M) ∈ˢ interp cv env phi(HoleMonotonicity.consList(firstn i fs)sigma)(readAt(hiAt ctx(length prog)+i)e)->
  Result prog i rp fvs fs sigma leaf ws.
Proof.
  intros owner G prog sigma accepted i rp fvs fs e kind nf kb trees ds leaf ws prefix params count before vars run path leaf_scope size tied typed element ys fitted.
  destruct(SourceNestedReading.reading env model phi ops normal ctx _ _ run _ typed)as[nf_type equal].
  apply(CallWalkSemantics.walked C M H cv env phi ctx prog(hiAt ctx(length prog)+i)(rp+length fvs)
    nf ds leaf ws(callSubst ctx prog fvs)path leaf_scope ltac:(lia)).
  - exact(SourceAdmittedCallImages.checked C M H cv env ctx own blocks ns phi base xs root frames owner G prog sigma accepted parameters rp fvs i params before vars).
  - exact size.
  - exact tied.
  - exact(SourceAdmittedCallFrame.checked C M H cv env ctx own blocks ns phi base xs root owner G prog sigma accepted i rp fvs fs prefix params count before vars).
  - exact nf_type.
  - exact(eq_rect _ (fun t=>nth i fs(P.pt C M) ∈ˢ t)element _ equal).
  - exact fitted.
Qed.
End Calls.
End SourceFieldCallCore.
Print Assumptions SourceFieldCallCore.checked.
