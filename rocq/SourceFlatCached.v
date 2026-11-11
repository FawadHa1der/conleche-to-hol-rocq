(** The exact memoized byte checker reproduces a finite source fold.
    At that actual replay fuel, the explicit flat/own trace test supplies
    the constructed foundation and excludes False theorem records. The
    eligibility condition is syntactic, not an assumed model or service;
    unrestricted nested presentations remain separate work. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend
  Frontend ExportC BlockInstall HoleAcc CoreReduction CoreKnot NatWfChecks SourceCheckDecl SourcePreparation
  SourceFoundation SourceFlatScope SourceFlatFoundation SourceFlatFalse CachedConcreteFrontend CachedGeneralFrontend.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFlatCached.
Import BlockInstallation.
Section Pipeline.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Definition Eligible(ds:list Declaration):Prop:=forall fuel out,
  SourceCheckDecl.checkDeclsPure mode(CoreKnot.opsAt mode fuel)pins ds=ret out->
  SourceFlatScope.trace mode(CoreKnot.opsAt mode fuel)pins Env_empty ds=true.
Theorem declarations:forall ds out,Eligible ds->CachedConcreteFrontend.declarations mode pins ds=inr out->
  exists model:EnvModel out,SourceFoundation.Holds C M H out model.
Proof.
  intros ds out scope run;destruct(CachedGeneralFrontend.declarations mode pins ds out run)as[fuel[pure rest]].
  exact(SourceFlatFoundation.empty_start C M H fuel mode pins verified OccChoice TupleExt TreeMeta ds out(scope fuel out pure)pure).
Qed.
Theorem bytes:forall pre chunks out,
  (forall st,ExportC.parseChunks chunks=inr st->Eligible(SourcePreparation.prepare pre(st_decls st)))->
  CachedConcreteFrontend.run mode pins pre chunks=inr out->
  exists st fuel(model:EnvModel out),ExportC.parseChunks chunks=inr st /\
    SourceCheckDecl.checkDeclsPure mode(CoreKnot.opsAt mode fuel)pins(SourcePreparation.prepare pre(st_decls st))=ret out /\
    SourceFoundation.Holds C M H out model /\
    forall cv value,cv_type cv=EConst falseName[]->~In(DeclThm cv value)(SourcePreparation.prepare pre(st_decls st)).
Proof.
  intros pre chunks out scope run.
  destruct(CachedGeneralFrontend.bytes mode pins pre chunks out run)as[st[fuel[parse[pure rest]]]].
  pose proof(scope st parse fuel out pure)as eligible.
  destruct(SourceFlatFoundation.empty_start C M H fuel mode pins verified OccChoice TupleExt TreeMeta _ out eligible pure)as[model foundation].
  exists st,fuel,model;split;[exact parse|split;[exact pure|split;[exact foundation|]]].
  exact(SourceFlatFalse.fold_no_false C M H fuel mode pins verified OccChoice TupleExt TreeMeta _ Env_empty
    (@EnvModel_empty V ST)out(SourceFoundation.empty C M H)eligible pure).
Qed.
End Pipeline.
End SourceFlatCached.
Print Assumptions SourceFlatCached.bytes.
