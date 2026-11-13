(** Every node of the same executed pass forest reflects its ancestor
    context from the constructed constructor model to the former model.
    All initial syntactic obligations come from accepted declarations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot BlockHoleFacts BlockCheckedFrames
  NestedConstructorConstruction NestedPassFacts SourceSignedFoundation
  SourceIndependentContextReflection SourceConstructedContextReflection SourceForestReadiness
  SourceNodeReadyMotive SourceStackBindings SourcePosTree SourcePassVisitForest AcceptedBlockFrames.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedForestReflection.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(prior:SourceSignedFoundation.State C M H env old)
  (mode:CheckMode)(fuel:nat)(decl:list ConstantInfo)(raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Hypothesis verified:verifiedChecks mode=true.
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl raw q out result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl raw q out result).
Local Abbreviation middle:=(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q out result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation root:=(ctxParams ctx++holes).
Local Abbreviation facts:=(NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result).
Local Abbreviation Ready phi:=(SourceConstructedContextReflection.Ready C M H env old mode fuel decl raw q out result phi).
Theorem checked:forall phi trees,SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees->
  SourceNodeReadyMotive.Forest ctx root(Ready phi)trees.
Proof.
  intros phi trees execution.
  pose proof(NestedPassFacts.context _ _ _ _ _ _ _ facts)as context_run.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)as[names[levels[params[count holes_run]]]].
  assert(unique:NoDup(ctxNames ctx)).
  { apply(NestedPassFacts.names_unique _ _ _ _ _ _ _ facts).
    destruct(checkBlock_run _ _ _ _ _(NestedConstructorConstruction.accepted_run C M H env old mode fuel decl raw q out result))as[ctors[unique rest]];exact unique. }
  apply(SourceForestReadiness.executed(CoreKnot.opsAt mode fuel)q ctx holes(Ready phi)).
  - exact(AcceptedBlockFrames.depth _ _ _ _ _ context_run).
  - exact(AcceptedBlockFrames.bindings _ _ _ _ _ _ _ _ _
      (NestedPassFacts.formers _ _ _ _ _ _ _ facts)context_run unique).
  - symmetry;exact(proj1(BlockHoleFacts.nestHoles_vars _ _ holes_run)).
  - exact holes_run.
  - unfold SourceConstructedContextReflection.Ready;rewrite SourceStackBindings.empty.
    exact(SourceConstructedContextReflection.root_reflection C M H env old prior mode fuel decl raw q out result phi).
  - exact(SourceConstructedContextReflection.derived C M H env old prior mode fuel decl raw q out result verified phi).
  - exact(BlockCheckedFrames.constructors _ _ _ _ _ _ _(NestedPassFacts.groups _ _ _ _ _ _ _ facts)).
  - exact execution.
Qed.
Theorem node:forall phi trees t,SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees->
  In t(SourcePosTree.forest trees)->
  SourceIndependentContextReflection.Reflect(passEnv q)envC(em_cval first)(em_cval middle)phi
    (SourceStackBindings.vars ctx root(SourcePosTree.ancestor t)).
Proof. intros phi trees t execution inside;exact(proj1(proj1(Forall_forall _ _)(checked phi trees execution)t inside)). Qed.
End Constructed.
End SourceConstructedForestReflection.
Print Assumptions SourceConstructedForestReflection.node.
