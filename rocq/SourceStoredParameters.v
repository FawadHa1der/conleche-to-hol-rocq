(** A successful source inference of an installed container applied to
    its parameters derives the recorded parameter satisfaction. The
    executed argument checks handle Prop; no non-point application or
    caller-supplied parameter fit is required. *)
From Stdlib Require Import Lists.List micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall
  OpenSyntaxFacts OpenTyping SourceFrame SourceContext SourceClaims SourceConstants SourceIotaCertificates
  CoreReduction CoreKnot SpinalInferenceInverse SourceSpinalPrefix SourceConstructorResidual
  HoleMono StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredContainerLeaf StoredParameterFit LevelCompare.
Import ListNotations.
Unset Implicit Arguments.
Module SourceStoredParameters.
Import BlockInstallation OpenSyntaxFacts OpenTyping SourceFrame SourceContext CoreReduction CoreKnot.
Section Parameters.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(mode:CheckMode)(d:nat)(gamma:list Expr)(rho:nat->V).
Local Abbreviation cval:=(em_cval model).
Hypothesis infer_calls:forall fuel e T,infer(pureKnot mode fuel)env d e=ret T->SourceClaims.Full env model phi d e T.
Hypothesis defeq_calls:forall fuel a b,defeq(pureKnot mode fuel)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis eager_calls:forall fuel a b,defeqE(pureKnot mode fuel)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Variables(datum:StoredLfpDatum.Data V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Theorem own_fitted:forall member cv caps us args fuel out psi,
  member<StoredLfpDatum.members datum->Env_find env(StoredLfpDatum.member datum member)=Some(CIInd cv caps)->
  (forall psi,length args=length(StoredLfpDatum.params datum psi))->
  length gamma=d->Sat cval env phi gamma rho->
  Forall(SourceIotaCertificates.Good env model phi d gamma rho)args->
  infer(pureKnot mode fuel)env d(mkAppN(EConst(StoredLfpDatum.member datum member)us)args)=ret out->
  length us=length(cv_lparams cv) /\
  HoleMonotonicity.SpineFit cval env phi rho
    (map(instantiateLevels(cv_lparams cv)us)(StoredLfpDatum.ownParams datum member psi))
    (map(fun a=>interp cval env phi rho(readAt d a))args).
Proof.
  intros member cv caps us args fuel out psi bound found count depth sat arguments run.
  destruct(SpinalInferenceInverse.constant args mode env d _ us(CIInd cv caps)fuel out found run)
    as[arity[chainFuel chain]];cbn[toConstantVal]in arity,chain.
  split;[exact arity|].
  destruct(StoredFormerSyntax.telescope env cval datum syntax member bound)
    as[other[info[lookup[rawBound[closed[declared[support shape]]]]]]].
  rewrite found in lookup;inversion lookup;subst other info.
  assert(rawScope:SourceConstants.ClosedWithParams(cv_lparams cv)(cv_type cv)).
  { split;[exact declared|split;[exact closed|]].
    pose proof(proj1(SourceFrame.bounded_spec _ 0)rawBound);lia. }
  set(T:=instantiateLevels(cv_lparams cv)us(cv_type cv))in *.
  destruct(SourceConstants.inst_closed _ _ _ arity rawScope)as[free scoped];fold T in free,scoped.
  assert(good:SourceIotaCertificates.Good env model phi d gamma rho T).
  { split;[exact(SourceConstants.closed_frame d T free scoped)|].
    destruct(ctx_nil_leaves cval env phi d gamma T depth(SourceConstants.closed_leaves T free))as[context grading].
    exact(conj context(grading rho sat)). }
  assert(typed:WellDenoted cval env phi rho T).
  { unfold T;rewrite instantiateLevels_defined by(exact declared||symmetry;exact arity).
    exact(proj1(@em_type_ok V ST env model _(CIInd cv caps)found phi rho us arity)). }
  destruct(shape psi)as[s[type level]].
  assert(owncount:length(StoredLfpDatum.ownParams datum member psi)=length args).
  { rewrite(StoredLfpDatum.parameter_length C M H datum cval clause member bound);symmetry;exact(count psi). }
  assert(strip:InductiveBlocks.stripPis(length args)(cv_type cv)=
    Some(StoredLfpDatum.ownParams datum member psi,InductiveBlocks.mkPis(StoredLfpDatum.indexFields datum member psi)(ESort s))).
  { rewrite type,<-owncount,StoredContainerLeaf.mkPis_append;apply StoredContainerLeaf.strip_prefix. }
  pose proof(SourceConstructorResidual.strip_levels _ _ _ _(cv_lparams cv)us strip)as specialized.
  fold T in specialized.
  exact(SourceSpinalPrefix.fitted env model phi mode chainFuel d gamma rho
    (infer_calls chainFuel)(defeq_calls chainFuel)(eager_calls chainFuel)sat
    args T out _ _ chain free specialized good arguments typed).
Qed.
Theorem inferred:forall member cv caps us args fuel out,
  member<StoredLfpDatum.members datum->Env_find env(StoredLfpDatum.member datum member)=Some(CIInd cv caps)->
  (forall psi,length args=length(StoredLfpDatum.params datum psi))->
  length gamma=d->Sat cval env phi gamma rho->
  Forall(SourceIotaCertificates.Good env model phi d gamma rho)args->
  infer(pureKnot mode fuel)env d(mkAppN(EConst(StoredLfpDatum.member datum member)us)args)=ret out->
  length us=length(cv_lparams cv) /\
  StoredLfpDatum.ParameterSat C M H datum(Level_substFn phi(cv_lparams cv)us)
    (HoleMonotonicity.consList(map(fun a=>interp cval env phi rho(readAt d a))args)rho).
Proof.
  intros member cv caps us args fuel out bound found count depth sat arguments run.
  destruct(own_fitted member cv caps us args fuel out(Level_substFn phi(cv_lparams cv)us)
    bound found count depth sat arguments run)as[arity fit];split;[exact arity|].
  exact(StoredParameterFit.specialized C M H env cval datum clause signature syntax member cv caps us phi rho
    _ bound found arity fit).
Qed.
Theorem preserving:forall member cv caps us args fuel out,
  member<StoredLfpDatum.members datum->Env_find env(StoredLfpDatum.member datum member)=Some(CIInd cv caps)->
  (forall psi,length args=length(StoredLfpDatum.params datum psi))->
  length gamma=d->Sat cval env phi gamma rho->
  Forall(SourceIotaCertificates.Good env model phi d gamma rho)args->
  infer(pureKnot mode fuel)env d(mkAppN(EConst(StoredLfpDatum.member datum member)us)args)=ret out->
  length us=length(cv_lparams cv) /\
  StoredLfpDatum.ParameterSat C M H datum(UniverseCompare.substFn phi(cv_lparams cv)us)
    (HoleMonotonicity.consList(map(fun a=>interp cval env phi rho(readAt d a))args)rho).
Proof.
  intros member cv caps us args fuel out bound found count depth sat arguments run.
  destruct(own_fitted member cv caps us args fuel out(UniverseCompare.substFn phi(cv_lparams cv)us)
    bound found count depth sat arguments run)as[arity fit];split;[exact arity|].
  exact(StoredParameterFit.preserving C M H env cval datum clause signature syntax member cv caps us phi rho
    _ bound found fit).
Qed.
End Parameters.
End SourceStoredParameters.
Print Assumptions SourceStoredParameters.inferred.
