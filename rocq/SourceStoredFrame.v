(** Actual source parameter inference establishes the stored parameter
    frame over any chosen base, in particular the source keyFrame base
    below the current prefix. The change of base is derived from the
    installed former's closed raw telescope. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall
  OpenTyping SourceClaims SourceIotaCertificates CoreReduction CoreKnot HoleMono LevelCompare
  StoredLfpDatum StoredFormerSignature StoredFormerSyntax SourceStoredParameters StoredParameterBase.
Unset Implicit Arguments.
Module SourceStoredFrame.
Import BlockInstallation OpenTyping CoreReduction CoreKnot.
Section Frame.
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
Theorem preserving_at_base:forall member cv caps us args fuel out base,
  member<StoredLfpDatum.members datum->Env_find env(StoredLfpDatum.member datum member)=Some(CIInd cv caps)->
  (forall psi,length args=length(StoredLfpDatum.params datum psi))->
  length gamma=d->Sat cval env phi gamma rho->
  Forall(SourceIotaCertificates.Good env model phi d gamma rho)args->
  infer(pureKnot mode fuel)env d(mkAppN(EConst(StoredLfpDatum.member datum member)us)args)=ret out->
  length us=length(cv_lparams cv) /\
  StoredLfpDatum.ParameterSat C M H datum(UniverseCompare.substFn phi(cv_lparams cv)us)
    (HoleMonotonicity.consList(map(fun a=>interp cval env phi rho(readAt d a))args)base).
Proof.
  intros member cv caps us args fuel out base bound found count depth sat arguments run.
  destruct(SourceStoredParameters.preserving C M H env model phi mode d gamma rho
    infer_calls defeq_calls eager_calls datum clause signature syntax member cv caps us args fuel out
    bound found count depth sat arguments run)as[arity parameters];split;[exact arity|].
  apply(StoredParameterBase.rebase C M H env cval datum clause signature syntax member _ _ rho base bound).
  - rewrite length_map;apply count.
  - exact parameters.
Qed.
End Frame.
End SourceStoredFrame.
Print Assumptions SourceStoredFrame.preserving_at_base.
