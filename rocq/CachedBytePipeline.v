(** Complete record decoding and exact preparation feed the actual
    indexed, shared-cache two-phase driver. Successful basis-backed
    inputs construct the primitive-foundation model and the actual
    memoized checker laws; complete False records are rejected. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics Frontend ExportC
  BlockInstall CoreReduction CoreKnot SourceIndex SourcePreparation SourceCheckDecl SourcePartialInvariant
  SourceReduceInvariant SourceDeclarationAcceptance CachedPending CachedExecutable CachedSound CachedFoundation
  CachedImmediate CachedStreamAcceptance.
Import ListNotations.
Unset Implicit Arguments.
Module CachedBytePipeline.
Import BlockInstallation.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Inductive Failure:=ParseFailure(reason:ExportC.Failure)|CheckFailure(reason:CachedPending.Failure).
Definition prepared mode pins installBlock pre ds:=
  CachedImmediate.declarations mode pins installBlock(SourcePreparation.prepare pre ds).
Definition run mode pins installBlock pre(chunks:list ByteArray):Failure+Env:=
  match ExportC.parseChunks chunks with
  |inl error=>inl(ParseFailure error)
  |inr st=>match prepared mode pins installBlock pre(st_decls st)with
    |inl error=>inl(CheckFailure error)|inr env=>inr env end end.
Definition Supported chunks:=forall st,ExportC.parseChunks chunks=inr st->Forall SourceDeclarationAcceptance.Supported(st_decls st).
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet)(installBlock:CachedImmediate.BlockInstaller).
Hypothesis verified:verifiedChecks mode=true.
Theorem accepted:forall pre chunks env,Forall SourceDeclarationAcceptance.Supported pre->Supported chunks->
  run mode pins installBlock pre chunks=inr env->
  exists st fuel,ExportC.parseChunks chunks=inr st/\
    SourceCheckDecl.checkDeclsPure mode(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))pins(SourcePreparation.prepare pre(st_decls st))=ret env/\
    exists model:EnvModel env,SourcePartialInvariant.Holds C M H env model/\SourceReduceInvariant.Certified env model.
Proof.
  intros pre chunks env hp hd hr;unfold run in hr.
  destruct(ExportC.parseChunks chunks)as[error|st]eqn:hparse;[discriminate|].
  destruct(prepared mode pins installBlock pre(st_decls st))as[error|out]eqn:hcheck;[discriminate|].
  inversion hr;subst out.
  destruct(CachedStreamAcceptance.accepted C M H mode pins installBlock verified _ env
    (SourcePreparation.closed_property _ pre(st_decls st)hp(hd st hparse))hcheck)as[f hf].
  exists st,f;split;[reflexivity|exact hf].
Qed.
Theorem checker:forall pre chunks env,Forall SourceDeclarationAcceptance.Supported pre->Supported chunks->
  run mode pins installBlock pre chunks=inr env->exists m:EnvModel env,
    forall phi mode' fuel,verifiedChecks mode'=true->
      CachedSound.Sound env m phi mode'(CachedExecutable.knot mode'(SourceIndex.make env)fuel).
Proof.
  intros pre chunks env hp hd hr;destruct(accepted pre chunks env hp hd hr)as[st[f[hparse[hfold[m[hm hc]]]]]].
  exists m;intros;apply(CachedFoundation.invariant C M H env m hm);assumption.
Qed.
Theorem false_bytes_rejected:forall pre chunks,Forall SourceDeclarationAcceptance.Supported pre->Supported chunks->
  ExportC.ChunksHaveFalseRecords chunks->exists error,run mode pins installBlock pre chunks=inl error.
Proof.
  intros pre chunks hp hd hfalse;unfold run.
  destruct(ExportC.parseChunks chunks)as[error|st]eqn:hparse;[exists(ParseFailure error);reflexivity|].
  destruct(@ExportC.parseChunks_hasFalse chunks st hfalse hparse)as[n[value hin]].
  destruct(CachedStreamAcceptance.rejected C M H mode pins installBlock verified(SourcePreparation.prepare pre(st_decls st))
    (mkConstantVal n[](EConst falseName[]))value(SourcePreparation.closed_property _ pre(st_decls st)hp(hd st hparse))
    (SourcePreparation.keeps pre(st_decls st)_ hin)eq_refl)as[error he].
  change(prepared mode pins installBlock pre(st_decls st)=inl error)in he;rewrite he;exists(CheckFailure error);reflexivity.
Qed.
End Foundation.
End CachedBytePipeline.
Print Assumptions CachedBytePipeline.accepted.
Print Assumptions CachedBytePipeline.checker.
Print Assumptions CachedBytePipeline.false_bytes_rejected.
