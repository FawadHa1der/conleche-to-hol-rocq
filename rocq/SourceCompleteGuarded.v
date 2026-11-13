(** Unrestricted checker semantics at the guarded, located byte endpoint.
    Accepted input derives its own address-space bound; no declaration
    eligibility, caller model, or runtime service is a theorem premise. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  Frontend ExportC ExportLocated BlockInstall HoleAcc CoreKnot NatWfChecks SourceCheckDecl SourcePreparation
  SourceFoundation SourceCapableFoundation SourceCompleteFrontend SourceGuardedFrontend
  SourcePreludeParse SourcePreludeFrontend SourceIndex CachedExecutable CachedSound.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCompleteGuarded.
Import BlockInstallation.
Local Opaque SourceGuardedFrontend.run SourcePreludeFrontend.run ExportLocated.addressSpace ExportC.parseChunks.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem accepted:forall chunks out,SourceGuardedFrontend.run mode pins chunks=inr out->
  length(concatBytes chunks)<ExportLocated.addressSpace /\
  exists st fuel(model:EnvModel out),ExportC.parseChunks chunks=inr st /\
    SourceCheckDecl.checkDeclsPure mode(CoreKnot.opsAt mode fuel)pins
      (SourcePreparation.prepare SourcePreludeParse.declarations(st_decls st))=ret out /\
    inhabited(SourceCapableFoundation.State C M H out model) /\
    SourceFoundation.Holds C M H out model /\
    forall cv value,cv_type cv=EConst falseName[]->
      ~In(DeclThm cv value)(SourcePreparation.prepare SourcePreludeParse.declarations(st_decls st)).
Proof.
  intros chunks out success;apply SourceGuardedFrontend.accepted_iff in success as[bound checked].
  split;[exact bound|exact(SourceCompleteFrontend.accepted C M H mode pins verified OccChoice TupleExt TreeMeta chunks out checked)].
Qed.
Theorem model_exists:forall chunks out,SourceGuardedFrontend.run mode pins chunks=inr out->inhabited(Model out).
Proof.
  intros chunks out success;apply SourceGuardedFrontend.accepted_iff in success as[bound checked].
  exact(SourceCompleteFrontend.model_exists C M H mode pins verified OccChoice TupleExt TreeMeta chunks out checked).
Qed.
Theorem no_false_constant:forall chunks out ci,SourceGuardedFrontend.run mode pins chunks=inr out->
  In ci(env_consts out)->cv_type(toConstantVal ci)=EConst falseName[]->False.
Proof.
  intros chunks out ci success;apply SourceGuardedFrontend.accepted_iff in success as[bound checked].
  exact(SourceCompleteFrontend.no_false_constant C M H mode pins verified OccChoice TupleExt TreeMeta chunks out ci checked).
Qed.
Theorem checker:forall chunks out,SourceGuardedFrontend.run mode pins chunks=inr out->
  exists model:EnvModel out,forall phi mode' fuel,verifiedChecks mode'=true->
    CachedSound.Sound out model phi mode'(CachedExecutable.knot mode'(SourceIndex.make out)fuel).
Proof.
  intros chunks out success;apply SourceGuardedFrontend.accepted_iff in success as[bound checked].
  exact(SourceCompleteFrontend.checker C M H mode pins verified OccChoice TupleExt TreeMeta chunks out checked).
Qed.
Theorem rejected:forall chunks,ExportC.ChunksHaveFalseRecords chunks->
  exists error,SourceGuardedFrontend.run mode pins chunks=inl error.
Proof.
  intros chunks records;destruct(SourceGuardedFrontend.run mode pins chunks)as[error|out]eqn:success;
    [exists error;reflexivity|].
  apply SourceGuardedFrontend.accepted_iff in success as[bound checked].
  destruct(SourceCompleteFrontend.rejected C M H mode pins verified OccChoice TupleExt TreeMeta chunks records)as[error failure].
  pose proof(eq_trans(eq_sym failure)checked)as impossible;discriminate impossible.
Qed.
End Foundation.
End SourceCompleteGuarded.
Print Assumptions SourceCompleteGuarded.accepted.
Print Assumptions SourceCompleteGuarded.rejected.
