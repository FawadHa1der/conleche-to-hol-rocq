(** The concrete sequential cached frontend: the general-block installer
    is the actual stateful implementation, not a caller-supplied function.
    Foundation theorems retain the currently proved declaration scope. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics Frontend ExportC
  BlockParts BlockInstall SourcePins CoreReduction CoreKnot SourceIndex SourcePreparation SourceCheckDecl SourcePartialInvariant
  SourceReduceInvariant SourceDeclarationAcceptance CachedExecutable CachedSound CachedImmediate
  CachedBlockTail CachedBytePipeline.
Import ListNotations.
Unset Implicit Arguments.
Module CachedConcreteFrontend.
Import BlockInstallation.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Definition installer mode:=CachedBlockTail.checkBlock mode CoreKnot.checkFuel.
Definition declarations mode pins:=CachedImmediate.declarations mode pins(installer mode).
Definition prepared mode pins pre ds:=declarations mode pins(SourcePreparation.prepare pre ds).
Definition run mode pins pre chunks:=CachedBytePipeline.run mode pins(installer mode)pre chunks.
Theorem recognized_inductive:forall mode pins fe block np p,
  SourcePins.SourcePins.basisPinHit block=None->SourcePins.SourcePins.indParamsOk np block=true->
  InductiveBlocks.blockParts np block=Some p->
  CachedImmediate.check mode CoreKnot.checkFuel pins(installer mode)fe(DeclInd block np)=
    CachedBlockTail.checkBlock mode CoreKnot.checkFuel fe block p.
Proof. intros;unfold CachedImmediate.check,CachedImmediate.inductive;rewrite H,H0,H1;reflexivity. Qed.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Theorem accepted:forall pre chunks env,Forall SourceDeclarationAcceptance.Supported pre->CachedBytePipeline.Supported chunks->
  run mode pins pre chunks=inr env->
  exists st fuel,ExportC.parseChunks chunks=inr st /\
    SourceCheckDecl.checkDeclsPure mode(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))pins(SourcePreparation.prepare pre(st_decls st))=ret env /\
    exists model:EnvModel env,SourcePartialInvariant.Holds C M H env model /\SourceReduceInvariant.Certified env model.
Proof. exact(CachedBytePipeline.accepted C M H mode pins(installer mode)verified). Qed.
Theorem checker:forall pre chunks env,Forall SourceDeclarationAcceptance.Supported pre->CachedBytePipeline.Supported chunks->
  run mode pins pre chunks=inr env->exists m:EnvModel env,forall phi mode' fuel,verifiedChecks mode'=true->
    CachedSound.Sound env m phi mode'(CachedExecutable.knot mode'(SourceIndex.make env)fuel).
Proof. exact(CachedBytePipeline.checker C M H mode pins(installer mode)verified). Qed.
Theorem false_bytes_rejected:forall pre chunks,Forall SourceDeclarationAcceptance.Supported pre->CachedBytePipeline.Supported chunks->
  ExportC.ChunksHaveFalseRecords chunks->exists error,run mode pins pre chunks=inl error.
Proof. exact(CachedBytePipeline.false_bytes_rejected C M H mode pins(installer mode)verified). Qed.
End Foundation.
End CachedConcreteFrontend.
Print Assumptions CachedConcreteFrontend.accepted.
Print Assumptions CachedConcreteFrontend.checker.
Print Assumptions CachedConcreteFrontend.false_bytes_rejected.
