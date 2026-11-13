(** The exact pinned-prelude parser and memoized frontend construct the
    unrestricted persistent foundation and reject complete False theorem
    records. Scanner correspondence to the upstream implementation is a
    separate obligation from these theorems about this executable pipeline. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  Frontend ExportC BlockInstall HoleAcc CoreKnot NatWfChecks SourceCheckDecl SourcePreparation
  SourceFoundation SourceCapableFoundation SourceCompleteCached CachedConcreteFrontend
  SourcePreludeBytes SourcePreludeParse SourcePreludeFrontend SourceIndex CachedExecutable CachedSound.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCompleteFrontend.
Import BlockInstallation SourcePreludeFrontend.
Local Opaque ExportC.parseChunks SourcePreludeBytes.chunks SourcePreludeParse.declarations.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem accepted:forall chunks out,run mode pins chunks=inr out->
  exists st fuel(model:EnvModel out),ExportC.parseChunks chunks=inr st /\
    SourceCheckDecl.checkDeclsPure mode(CoreKnot.opsAt mode fuel)pins
      (SourcePreparation.prepare SourcePreludeParse.declarations(st_decls st))=ret out /\
    inhabited(SourceCapableFoundation.State C M H out model) /\
    SourceFoundation.Holds C M H out model /\
    forall cv value,cv_type cv=EConst falseName[]->
      ~In(DeclThm cv value)(SourcePreparation.prepare SourcePreludeParse.declarations(st_decls st)).
Proof.
  intros chunks out success;unfold run in success;rewrite builtin_parsed in success.
  destruct(CachedConcreteFrontend.run mode pins SourcePreludeParse.declarations chunks)as[error|next]eqn:check;
    [discriminate|inversion success;subst next].
  exact(SourceCompleteCached.bytes C M H mode pins verified OccChoice TupleExt TreeMeta
    SourcePreludeParse.declarations chunks out check).
Qed.
Theorem model_exists:forall chunks out,run mode pins chunks=inr out->inhabited(Model out).
Proof.
  intros chunks out success;destruct(accepted chunks out success)as[st[fuel[model rest]]].
  constructor;exact(Model_of_EnvModel model).
Qed.
Theorem no_false_constant:forall chunks out ci,run mode pins chunks=inr out->
  In ci(env_consts out)->cv_type(toConstantVal ci)=EConst falseName[]->False.
Proof.
  intros chunks out ci success inside ty.
  destruct(accepted chunks out success)as[st[fuel[model rest]]].
  destruct(@em_mem V ST out model ci inside(fun _=>0)(fun _=>empty))as[denoted member].
  rewrite ty in denoted,member;cbn[WellDenoted interp]in denoted,member.
  destruct denoted as[fc[found levels]].
  rewrite found in member;rewrite(@em_false_empty V ST out model fc _ found)in member.
  exact(not_mem_empty member).
Qed.
Theorem checker:forall chunks out,run mode pins chunks=inr out->
  exists model:EnvModel out,forall phi mode' fuel,verifiedChecks mode'=true->
    CachedSound.Sound out model phi mode'(CachedExecutable.knot mode'(SourceIndex.make out)fuel).
Proof.
  intros chunks out success;destruct(accepted chunks out success)as[st[fuel[model[parse[pure[state[foundation nofalse]]]]]]].
  exists model;exact(SourceFoundation.cached C M H out model foundation).
Qed.
Theorem rejected:forall chunks,ExportC.ChunksHaveFalseRecords chunks->
  exists error,run mode pins chunks=inl error.
Proof.
  intros chunks records;destruct(run mode pins chunks)as[error|out]eqn:success;
    [exists error;reflexivity|].
  destruct(accepted chunks out success)as[st[fuel[model[parsed[checked[state[foundation nofalse]]]]]]].
  destruct(@ExportC.parseChunks_hasFalse chunks st records parsed)as[name[value member]].
  exfalso;apply(nofalse(mkConstantVal name[](EConst falseName[]))value eq_refl).
  exact(SourcePreparation.keeps SourcePreludeParse.declarations(st_decls st)_ member).
Qed.
End Foundation.
End SourceCompleteFrontend.
Print Assumptions SourceCompleteFrontend.accepted.
Print Assumptions SourceCompleteFrontend.model_exists.
Print Assumptions SourceCompleteFrontend.no_false_constant.
Print Assumptions SourceCompleteFrontend.checker.
Print Assumptions SourceCompleteFrontend.rejected.
