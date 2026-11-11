(** Exact cached byte acceptance builds the persistent typed container
    presentations in the same final model, within the visible flat/own
    trace scope. Later nested use consumes constructed signatures. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  Frontend ExportC BlockInstall HoleAcc CoreKnot NatWfChecks SourceCheckDecl SourcePreparation
  SourceFlatCached SourceSignedFoundation SourceSignedFlatFold CachedConcreteFrontend CachedGeneralFrontend.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSignedCached.
Import BlockInstallation.
Section Pipeline.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem declarations:forall ds out,SourceFlatCached.Eligible mode pins ds->
  CachedConcreteFrontend.declarations mode pins ds=inr out->
  exists model:EnvModel out,inhabited(SourceSignedFoundation.State C M H out model).
Proof.
  intros ds out scope run;destruct(CachedGeneralFrontend.declarations mode pins ds out run)as[fuel[pure rest]].
  exact(SourceSignedFlatFold.empty_start C M H fuel mode pins verified OccChoice TupleExt TreeMeta ds out(scope fuel out pure)pure).
Qed.
Theorem bytes:forall pre chunks out,
  (forall st,ExportC.parseChunks chunks=inr st->SourceFlatCached.Eligible mode pins(SourcePreparation.prepare pre(st_decls st)))->
  CachedConcreteFrontend.run mode pins pre chunks=inr out->
  exists st fuel(model:EnvModel out),ExportC.parseChunks chunks=inr st /\
    SourceCheckDecl.checkDeclsPure mode(CoreKnot.opsAt mode fuel)pins(SourcePreparation.prepare pre(st_decls st))=ret out /\
    inhabited(SourceSignedFoundation.State C M H out model).
Proof.
  intros pre chunks out scope run.
  destruct(CachedGeneralFrontend.bytes mode pins pre chunks out run)as[st[fuel[parse[pure rest]]]].
  destruct(SourceSignedFlatFold.empty_start C M H fuel mode pins verified OccChoice TupleExt TreeMeta _ out
    (scope st parse fuel out pure)pure)as[model state].
  exists st,fuel,model;split;[exact parse|split;assumption].
Qed.
End Pipeline.
End SourceSignedCached.
Print Assumptions SourceSignedCached.bytes.
