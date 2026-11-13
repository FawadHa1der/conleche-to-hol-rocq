(** Exact pass metadata and old-model source services used by actual
    call extraction. All are derived from the same accepted Result. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics HoleAcc
  BlockParts BlockInstall BlockPositivity BlockTail BlockRecursor CoreKnot BlockHoleFacts BlockCheckedFrames
  NestedConstructorConstruction NestedStoredDatum NestedPassFacts SourceSignedFoundation SourceConstructorContext
  SourceConstructedContextReflection SourceConstructedPrefixContext SourceReflectedNodeContexts
  SourceSignedContext StoredPresentationVisibility SourceNodeReadyMotive SourceForestReadiness
  SourceNodeContextMotive SourceNodeReadback SourceNodeValuation SourcePosTree SourceStackBindings
  SourceIndependentContextReflection SourcePassVisitForest SourceVariableBindings
  InstalledMinorConstructor OpenSyntaxFacts GeneratedPrefixClosed AcceptedBlockFrames SourceKnot
  SourceRecursorWitness HoleMono FlatTeleAcc StoredLfpDatum StoredContainerCoverage
  SourceConstructedTrueContexts SourceReflectedTrueParameters SourceConstructedNodeData SourceExecutedNodeRuns
  SourceNodeList SourceNodeParameterExtension LevelCompare SourceNodeRuns SourceFrame SourceNodeAdmission
  SourceConstructedNodeState SourceConstructedOwnParameters SourceNodeTop
  SourceCallCandidateLanding SourceCallContext SourceCallLeafTarget SourceDirectCallee SourceConstructedRootContext
  SourcePassContextParameters SourceInstalledInvariant CachedBlockStatic HoleBindingSyntax SourceOpenBindings SourceFrame FlatPosMono FormerLookupFacts NestedStageReadings
  SourceTargetClasses SourceFieldCallCore SourceCallLeafReading RestoredTelescopeSyntax RestoredRecursivePath SpineModel
  SourceConstructedRootAdmission SourceStoredFoundation SourceFoundation NestedStoredHoleContext SourceNodeChildAdmission SourceNodeParents SourceExecutedNodeParents
  SourceNodeOwners SourceNodeAdmissible StoredGroupValues NestedRec Tuple
  SourceConstructedFullContext SourceConstructedTrueParameters SourceContextValuation NestedContextSyntax NestedContextReindex NestedPosReindex.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedCallFacts.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(prior:SourceSignedFoundation.State C M H env old)
  (mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)(raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Hypothesis verified:verifiedChecks mode=true.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)
  (OccChoice:P.Meta(V->@HoleAccessibility.Occ V))(TreeMeta:P.Meta(Accessibility.BT V)).
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl raw q out result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl raw q out result).
Local Abbreviation middle:=(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q out result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation root:=(ctxParams ctx++holes).
Local Abbreviation source:=(NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result).
Local Abbreviation signed:=(SourceConstructedContextReflection.signed C M H env old prior mode fuel decl raw q out result).
Local Abbreviation presentations:=(StoredPresentationVisibility.presentations C M H(passEnv q)(em_cval first)
  (SourceSignedContext.recorded C M H _ _ _ signed)).
Theorem parameters:passParams q=ctxParams ctx.
Proof. exact(SourcePassContextParameters.checked _ _ _ _ _ _ _
  (NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result)
  (NestedPassFacts.context _ _ _ _ _ _ _ source)). Qed.
Theorem shapes:ctxNames ctx=InductiveBlocks.memberNames(passShape q) /\
  ctxNumParams ctx=InductiveBlocks.bs_nP(passShape q) /\length(ctxParams ctx)=ctxNumParams ctx.
Proof.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _(NestedPassFacts.context _ _ _ _ _ _ _ source))as[a[b[c[d e]]]].
  exact(conj a(conj c d)).
Qed.
Theorem unique:NoDup(ctxNames ctx).
Proof. exact(NestedStageReadings.names_unique C M H env old mode fuel decl raw q out result). Qed.
Theorem lookup:forall n,ctxFind ctx n=Env_find(passEnv q)n.
Proof. rewrite(FormerLookupFacts.context_find _ _ _ _ _(NestedPassFacts.context _ _ _ _ _ _ _ source));reflexivity. Qed.
Theorem parameter_scopes:Forall(FlatPositivityMono.Scoped(ctxNumParams ctx))(ctxParams ctx).
Proof.
  apply Forall_forall;intros e inside.
  pose proof(HoleBindingSyntax.frame_member(ctxParams ctx)
    (NestedStoredHoleContext.parameters_bound C M H env old mode fuel decl raw q out result
      (SourceFoundation.semantic C M H env old(SourceStoredFoundation.foundation C M H env old(SourceSignedFoundation.stored C M H env old prior)))verified)e inside)
    as[scoped[bounded rest]].
  split;[rewrite <-(proj2(proj2 shapes));exact(SourceFrame.wscoped_range _ _ scoped)|exact bounded].
Qed.
Theorem static:CachedBlockStatic.Holds env.
Proof.
  pose proof(SourceFoundation.semantic C M H env old(SourceStoredFoundation.foundation C M H env old(SourceSignedFoundation.stored C M H env old prior)))as installed.
  constructor;[exact(SourceInstalledInvariant.scoped C M H env old installed)|exact(SourceInstalledInvariant.rules C M H env old installed)|
    exact(SourceInstalledInvariant.rhs C M H env old installed)|exact(SourceInstalledInvariant.table_scope C M H env old installed)].
Qed.
Theorem normal:forall phi d e nf,opWhnf(CoreKnot.opsAt mode fuel)(passEnv q)d e=ret nf->SourceClaims.SourceClaims.Red(passEnv q)first phi d e nf.
Proof.
  intro phi;exact(SourceKnot.whnf_sound _ _ _ _(NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result phi mode fuel verified)).
Qed.
End Constructed.
End SourceConstructedCallFacts.
Print Assumptions SourceConstructedCallFacts.parameter_scopes.
Print Assumptions SourceConstructedCallFacts.normal.
