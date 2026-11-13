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
From ConLeche Require Import SourceConstructedTrueContexts SourceExecutedNodeRuns SourceNodeRuns SourceNodeScopes NestedPosDeriv SourceFrame SourceNodeAdmission.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedTrueGroupContext.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall NestedPositivity.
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
Variables(nested:bool)(table:list NestCtorNf)(rd:ClassRead)(initial:list TargetMajor)(cvs:list ConstantVal)
  (block:list ConstantInfo)(recs:list(ConstantVal*(TargetMajor*list Expr)))(g:ClassGen)(pre:list Expr)(gens:list ConstantVal).
Hypothesis facts:SourceRecursorWitness.Facts(CoreKnot.opsAt mode fuel)envC(passShape q)nested(ctxParams ctx)table rd initial cvs block recs g pre gens.
Theorem checked:forall phi base xs trees t,
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees->In t(SourcePosTree.forest trees)->
  let grown:=rev(grpNews(keyLevels(SourcePosTree.key t))(keyArgs(SourcePosTree.key t))
    (hiAt ctx(length(SourcePosTree.ancestor t)))(SourcePosTree.group t))++SourcePosTree.ancestor t in
  Sat(em_cval middle)envC phi(SourceVariableBindings.ContextOf(SourceStackBindings.vars ctx root grown))
    (SourceNodeValuation.trueVal C M H(em_cval middle)envC phi ctx base xs grown).
Proof.
  intros phi base xs trees t fit execution inside grown.
  pose proof(proj1(Forall_forall _ _)(SourceConstructedTrueContexts.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts phi base xs trees fit execution)t inside)as[ready[bound known]].
  pose proof(proj1(Forall_forall _ _)(SourceExecutedNodeRuns.checked _ _ _ _ _ execution)t inside)as run.
  pose proof(proj1(SourceConstructedPrefixContext.returned C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta phi nested table rd initial cvs block recs g pre gens base xs facts fit))as count.
  pose proof(SourceReflectedNodeContexts.frame C M H(passEnv q)first envC(em_cval middle)phi mode ctx base xs root
    (SourceConstructorContext.constructor_extension C M H env old mode fuel decl raw q out result)
    presentations(SourceSignedContext.coverage C M H _ _ _ signed)
    (SourceSignedContext.signatures C M H _ _ _ signed)(SourceSignedContext.syntax C M H _ _ _ signed)
    (SourceSignedContext.levels C M H _ _ _ signed)(SourceSignedContext.readings C M H _ _ _ signed)
    (fun f=>SourceKnot.infer_sound _ _ _ _(NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result phi mode f verified))
    (fun f=>SourceKnot.defeq_sound _ _ _ _(NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result phi mode f verified))
    (fun f=>SourceKnot.eager_sound _ _ _ _(NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result phi mode f verified))
    (AcceptedBlockFrames.depth _ _ _ _ _(NestedPassFacts.context _ _ _ _ _ _ _ source))count
    (SourceConstructedTrueContexts.parameters C M H env old mode fuel decl raw q out result)
    fuel(SourcePosTree.ancestor t)(keyLevels(SourcePosTree.key t))(keyArgs(SourcePosTree.key t))
    (SourcePosTree.group t)(SourcePosTree.children t)(proj1 run)ready bound known)as extended.
  assert(frames:Forall(SourceFrame.Frame(length(SourceStackBindings.vars ctx root(SourcePosTree.ancestor t))))(keyArgs(SourcePosTree.key t))).
  { rewrite(SourceStackBindings.depth ctx root(SourcePosTree.ancestor t)
      (AcceptedBlockFrames.depth _ _ _ _ _(NestedPassFacts.context _ _ _ _ _ _ _ source))).
    exact(SourceNodeAdmission.key_frames(passEnv q)mode ctx root fuel t run
      (AcceptedBlockFrames.depth _ _ _ _ _(NestedPassFacts.context _ _ _ _ _ _ _ source))(conj bound known)). }
  exact(proj2(proj2(extended frames))).
Qed.
End Constructed.
End SourceConstructedTrueGroupContext.
Print Assumptions SourceConstructedTrueGroupContext.checked.
