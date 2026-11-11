(** Semantic induction motives for the complete keyed positivity tree.
    The telescope premise below is the recursive induction result, not a
    stored-container model law. Constructor rows retain their real checks
    and exactly the telescope to which that induction result applies. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Primitive CoreBridge SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenTyping HoleMono FlatPosMono FlatTeleAcc SourceFrame SourceClaims SourceVariableBindings
  SourceOpenBindings ParameterContextBridge NestedPosDeriv NestedTelescopeAcc.
Import ListNotations.
Unset Implicit Arguments.
Module NestedAccRows.
Import BlockInstallation BlockPositivity OpenTyping NestedPositivity.
Section Motives.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)(w:nat).
Local Abbreviation cval:=(em_cval model).
Definition Row prog hi us ds names holes(cv:ConstantVal)(nf:nat):Prop:=
  Name_nodup(cv_lparams cv)=true/\exists crest ty sv kinds fields res trees,
    nestCrest names us ds holes(instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest/\
    opInfer ops env hi crest=ret ty/\opEnsureSort ops env hi ty=ret sv/\
    PosD ops env ctx(tele prog hi nf 0 crest kinds fields res)trees/\
    existsb(fun i=>negb(kindOrdinary(nth i kinds Ordinary))&&structUsedLater(closeTelescope fields hi res)0 i)(seq 0 nf)=false/\
    nestResHead res=true/\forallb(fun e=>negb(nestOcc(ctxNames ctx)(ctxNumParams ctx)hi e))(getAppArgs res)=true/\
    NestedTelescopeAcc.Telescope C M H env model phi ctx w prog hi crest fields.
Definition Rows prog hi us ds names holes cs:=forall cv nf,In(cv,nf)cs->Row prog hi us ds names holes cv nf.
Theorem nil:forall prog hi us ds names holes,Rows prog hi us ds names holes[].
Proof. intros prog hi us ds names holes cv nf member;contradiction. Qed.
Theorem cons:forall prog hi us ds names holes cv nf cs crest ty sv kinds fields res trees,
  Name_nodup(cv_lparams cv)=true->
  nestCrest names us ds holes(instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest->
  opInfer ops env hi crest=ret ty->opEnsureSort ops env hi ty=ret sv->
  PosD ops env ctx(tele prog hi nf 0 crest kinds fields res)trees->
  existsb(fun i=>negb(kindOrdinary(nth i kinds Ordinary))&&structUsedLater(closeTelescope fields hi res)0 i)(seq 0 nf)=false->
  nestResHead res=true->forallb(fun e=>negb(nestOcc(ctxNames ctx)(ctxNumParams ctx)hi e))(getAppArgs res)=true->
  NestedTelescopeAcc.Telescope C M H env model phi ctx w prog hi crest fields->Rows prog hi us ds names holes cs->
  Rows prog hi us ds names holes((cv,nf)::cs).
Proof.
  intros prog hi us ds names holes cv nf cs crest ty sv kinds fields res trees unique crest_run inferred sorted
    deriv unused head guard monotone rest cv' nf'[entry|member].
  - inversion entry;subst cv' nf';split;[exact unique|].
    exists crest,ty,sv,kinds,fields,res,trees;repeat split;assumption.
  - exact(rest cv' nf' member).
Qed.
End Motives.
End NestedAccRows.

Print Assumptions NestedAccRows.cons.
