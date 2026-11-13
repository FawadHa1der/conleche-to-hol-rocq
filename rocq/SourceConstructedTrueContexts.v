(** The same accepted pass forest is ready at all actual constructor-model
    read-back valuations. Initial satisfaction is derived from the fitted
    returned prefix; every nested step uses reflected old-model checking. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics HoleAcc
  BlockParts BlockInstall BlockPositivity BlockTail BlockRecursor CoreKnot BlockHoleFacts BlockCheckedFrames
  NestedConstructorConstruction NestedPassFacts SourceSignedFoundation SourceConstructorContext
  SourceConstructedContextReflection SourceConstructedPrefixContext SourceReflectedNodeContexts
  SourceSignedContext StoredPresentationVisibility SourceNodeReadyMotive SourceForestReadiness
  SourceNodeContextMotive SourceNodeReadback SourceNodeValuation SourcePosTree SourceStackBindings
  SourceIndependentContextReflection SourcePassVisitForest SourceVariableBindings
  InstalledMinorConstructor OpenSyntaxFacts GeneratedPrefixClosed AcceptedBlockFrames SourceKnot
  SourceRecursorWitness HoleMono FlatTeleAcc.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedTrueContexts.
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
Definition Ready phi base xs:=SourceReflectedNodeContexts.Ready C M H(passEnv q)first envC(em_cval middle)phi ctx base xs root.
Lemma parameters:Forall GeneratedPrefixClosed.Closed(ctxParams ctx).
Proof.
  destruct(InstalledMinorConstructor.first_opened _ _ _ _ _(NestedPassFacts.context _ _ _ _ _ _ _ source))as[cv[tail[member opened]]].
  apply Forall_forall;intros e inside;apply In_nth_error in inside as[i entry].
  destruct(proj2(OpenSyntaxFacts.openPisAtFvars_vars _ _ _ _ _ opened)i e entry)as[ty ->];reflexivity.
Qed.
Variables(nested:bool)(table:list NestCtorNf)(rd:ClassRead)(initial:list TargetMajor)(cvs:list ConstantVal)
  (block:list ConstantInfo)(recs:list(ConstantVal*(TargetMajor*list Expr)))(g:ClassGen)(pre:list Expr)(gens:list ConstantVal).
Hypothesis facts:SourceRecursorWitness.Facts(CoreKnot.opsAt mode fuel)envC(passShape q)nested(ctxParams ctx)table rd initial cvs block recs g pre gens.
Theorem checked:forall phi base xs trees,
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees->
  SourceNodeReadyMotive.Forest ctx root(Ready phi base xs)trees.
Proof.
  intros phi base xs trees fit execution.
  pose proof(NestedPassFacts.context _ _ _ _ _ _ _ source)as contextRun.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ contextRun)as[names[levels[params[count holesRun]]]].
  destruct(SourceConstructedPrefixContext.returned C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta phi nested table rd initial cvs block recs g pre gens base xs facts fit)
    as[prefixCount[rootBound[rootClosed rootSat]]].
  assert(initialReady:Ready phi base xs[]).
  { split.
    - rewrite SourceStackBindings.empty;exact(SourceConstructedContextReflection.root_reflection C M H env old prior mode fuel decl raw q out result phi).
    - exact(conj rootClosed rootSat). }
  apply(SourceForestReadiness.executed(CoreKnot.opsAt mode fuel)q ctx holes(Ready phi base xs)).
  - exact(AcceptedBlockFrames.depth _ _ _ _ _ contextRun).
  - exact rootBound.
  - symmetry;exact(proj1(BlockHoleFacts.nestHoles_vars _ _ holesRun)).
  - exact holesRun.
  - exact initialReady.
  - intros j ts run.
    eapply(SourceReflectedNodeContexts.derived C M H(passEnv q)first envC(em_cval middle)phi mode ctx base xs root
      (SourceConstructorContext.constructor_extension C M H env old mode fuel decl raw q out result)
      presentations(SourceSignedContext.coverage C M H _ _ _ signed)
      (SourceSignedContext.signatures C M H _ _ _ signed)(SourceSignedContext.syntax C M H _ _ _ signed)
      (SourceSignedContext.levels C M H _ _ _ signed)(SourceSignedContext.readings C M H _ _ _ signed)).
    + intros f;exact(SourceKnot.infer_sound _ _ _ _(NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result phi mode f verified)).
    + intros f;exact(SourceKnot.defeq_sound _ _ _ _(NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result phi mode f verified)).
    + intros f;exact(SourceKnot.eager_sound _ _ _ _(NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result phi mode f verified)).
    + intros f;exact(SourceKnot.whnf_sound _ _ _ _(NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result phi mode f verified)).
    + exact(AcceptedBlockFrames.depth _ _ _ _ _ contextRun).
    + exact prefixCount.
    + exact parameters.
    + exact initialReady.
    + exact run.
  - exact(BlockCheckedFrames.constructors _ _ _ _ _ _ _(NestedPassFacts.groups _ _ _ _ _ _ _ source)).
  - exact execution.
Qed.
Theorem node:forall phi base xs trees t,
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees->In t(SourcePosTree.forest trees)->
  Sat(em_cval middle)envC phi(SourceVariableBindings.ContextOf(SourceStackBindings.vars ctx root(SourcePosTree.ancestor t)))
    (SourceNodeValuation.trueVal C M H(em_cval middle)envC phi ctx base xs(SourcePosTree.ancestor t)).
Proof. intros;exact(proj2(proj2(proj1(proj1(Forall_forall _ _)(checked _ _ _ _ H0 H1)t H2)))). Qed.
End Constructed.
End SourceConstructedTrueContexts.
Print Assumptions SourceConstructedTrueContexts.node.
