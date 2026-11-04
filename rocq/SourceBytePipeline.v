(** Complete record decoding -> exact source preparation -> actual pure
    source declaration fold. The cached/indexed two-phase driver is a
    separate refinement; this pipeline never calls legacy checkDecls or
    its prepend-only preparePrelude. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics Frontend
  ExportC BlockInstall CoreReduction CoreKnot SourceKnot SourcePreparation SourcePreparedFold SourceDeclarationAcceptance.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBytePipeline.
Import BlockInstallation CoreReduction CoreKnot.
Inductive Failure:=ParseFailure(reason:ExportC.Failure)|CheckFailure(reason:BlockError).
Definition run mode ops pins pre(chunks:list ByteArray):Failure+Env:=
  match ExportC.parseChunks chunks with
  | inl error=>inl(ParseFailure error)
  | inr st=>match SourcePreparedFold.run mode ops pins pre(st_decls st)with
    | inl error=>inl(CheckFailure error)|inr env=>inr env end end.
Definition Supported chunks:=forall st,ExportC.parseChunks chunks=inr st ->
  Forall SourceDeclarationAcceptance.Supported(st_decls st).
Section Model.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(fuel:nat)(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Let ops:=checkerOps(pureKnot mode fuel).
Hypothesis verified:verifiedChecks mode=true.
Theorem checker : forall pre chunks env,Forall SourceDeclarationAcceptance.Supported pre ->Supported chunks ->
  run mode ops pins pre chunks=inr env ->exists m:EnvModel env,
    forall phi fuel' mode',verifiedChecks mode'=true ->SourceKnot.Sound env m phi(pureKnot mode' fuel').
Proof.
  intros pre chunks env hp hd hr;unfold run in hr.
  destruct(ExportC.parseChunks chunks)as[error|st]eqn:hparse;[discriminate|].
  destruct(SourcePreparedFold.run mode ops pins pre(st_decls st))as[error|out]eqn:hcheck;[discriminate|].
  inversion hr;subst out;exact(SourcePreparedFold.checker C M H fuel mode pins verified pre(st_decls st)env hp(hd st hparse)hcheck).
Qed.
Theorem false_bytes_rejected : forall pre chunks,
  Forall SourceDeclarationAcceptance.Supported pre ->Supported chunks ->ExportC.ChunksHaveFalseRecords chunks ->
  exists error,run mode ops pins pre chunks=inl error.
Proof.
  intros pre chunks hp hd hfalse;unfold run.
  destruct(ExportC.parseChunks chunks)as[error|st]eqn:hparse;[exists(ParseFailure error);reflexivity|].
  destruct(@ExportC.parseChunks_hasFalse chunks st hfalse hparse)as[n[value hin]].
  destruct(SourcePreparedFold.rejected C M H fuel mode pins verified pre(st_decls st)
    (mkConstantVal n[](EConst falseName[]))value hp(hd st hparse)hin eq_refl)as[error he].
  change (SourcePreparedFold.run mode ops pins pre(st_decls st)=inl error) in he.
  rewrite he;exists(CheckFailure error);reflexivity.
Qed.
End Model.
End SourceBytePipeline.
Print Assumptions SourceBytePipeline.checker.
Print Assumptions SourceBytePipeline.false_bytes_rejected.
