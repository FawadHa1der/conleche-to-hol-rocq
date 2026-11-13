(** Successful execution of the actual memoized byte checker constructs the
    complete persistent state at a finite pure replay fuel. No restriction
    on the accepted inductive declarations is imposed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend
  Frontend ExportC BlockInstall HoleAcc CoreReduction CoreKnot NatWfChecks SourceCheckDecl SourcePreparation
  SourceFoundation SourceStoredFoundation SourceSignedFoundation SourceCapableFoundation
  SourceCompleteFold SourceCompleteFalse CachedConcreteFrontend CachedGeneralFrontend
  SourceIndex CachedExecutable CachedSound.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCompleteCached.
Import BlockInstallation.
Section Pipeline.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem declarations:forall ds out,CachedConcreteFrontend.declarations mode pins ds=inr out->
  exists model:EnvModel out,inhabited(SourceCapableFoundation.State C M H out model).
Proof.
  intros ds out run;destruct(CachedGeneralFrontend.declarations mode pins ds out run)as[fuel[pure rest]].
  exact(SourceCompleteFold.empty_start C M H fuel mode pins verified OccChoice TupleExt TreeMeta ds out pure).
Qed.
Theorem bytes:forall pre chunks out,
  CachedConcreteFrontend.run mode pins pre chunks=inr out->
  exists st fuel(model:EnvModel out),ExportC.parseChunks chunks=inr st /\
    SourceCheckDecl.checkDeclsPure mode(CoreKnot.opsAt mode fuel)pins(SourcePreparation.prepare pre(st_decls st))=ret out /\
    inhabited(SourceCapableFoundation.State C M H out model) /\
    SourceFoundation.Holds C M H out model /\
    forall cv value,cv_type cv=EConst falseName[]->~In(DeclThm cv value)(SourcePreparation.prepare pre(st_decls st)).
Proof.
  intros pre chunks out run.
  destruct(CachedGeneralFrontend.bytes mode pins pre chunks out run)as[st[fuel[parse[pure rest]]]].
  destruct(SourceCompleteFold.empty_start C M H fuel mode pins verified OccChoice TupleExt TreeMeta _ out pure)as[model[state]].
  exists st,fuel,model;split;[exact parse|split;[exact pure|split;[constructor;exact state|split]]].
  - exact(SourceStoredFoundation.foundation C M H out model
      (SourceSignedFoundation.stored C M H out model(SourceCapableFoundation.signed C M H out model state))).
  - exact(SourceCompleteFalse.fold_no_false C M H fuel mode pins verified OccChoice TupleExt TreeMeta _ Env_empty
      (@EnvModel_empty V ST)out(SourceCapableFoundation.empty C M H)pure).
Qed.
Theorem checker:forall pre chunks out,CachedConcreteFrontend.run mode pins pre chunks=inr out->
  exists model:EnvModel out,forall phi mode' fuel,verifiedChecks mode'=true->
    CachedSound.Sound out model phi mode'(CachedExecutable.knot mode'(SourceIndex.make out)fuel).
Proof.
  intros pre chunks out run;destruct(bytes pre chunks out run)as[st[fuel[model[parse[pure[state[foundation nofalse]]]]]]].
  exists model;exact(SourceFoundation.cached C M H out model foundation).
Qed.
Theorem false_bytes_rejected:forall pre chunks,ExportC.ChunksHaveFalseRecords chunks->
  exists error,CachedConcreteFrontend.run mode pins pre chunks=inl error.
Proof.
  intros pre chunks records;destruct(CachedConcreteFrontend.run mode pins pre chunks)as[error|out]eqn:run;
    [exists error;reflexivity|].
  destruct(bytes pre chunks out run)as[st[fuel[model[parsed[checked[state[foundation nofalse]]]]]]].
  destruct(@ExportC.parseChunks_hasFalse chunks st records parsed)as[name[value member]].
  exfalso;apply(nofalse(mkConstantVal name[](EConst falseName[]))value eq_refl).
  exact(SourcePreparation.keeps pre(st_decls st)_ member).
Qed.
End Pipeline.
End SourceCompleteCached.
Print Assumptions SourceCompleteCached.bytes.
Print Assumptions SourceCompleteCached.checker.
Print Assumptions SourceCompleteCached.false_bytes_rejected.
