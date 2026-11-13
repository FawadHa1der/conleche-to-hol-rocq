(** The actual constructor stage preserves the canonical stored family
    and universe names of every executed outside node. These equalities
    concern only inductive lookups, not the changing constructor table. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot FormerLookupFacts
  NestedConstructorConstruction NestedPassFacts NestedContextReindex SourceConstructorContext
  SourceConstructedContextReflection SourceSignedFoundation SourceSignedContext StoredPresentationVisibility StoredContainerCoverage
  StoredLfpDatum StoredFamilySelection SourceInductiveNodeSelection SourceCanonicalNodeGroup SourcePosTree SourceNodeRuns SourceNodeList.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedNodeData.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(prior:SourceSignedFoundation.State C M H env old)
  (mode:CheckMode)(fuel:nat)(decl:list ConstantInfo)(raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl raw q out result).
Local Abbreviation middle:=(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q out result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation signed:=(SourceConstructedContextReflection.signed C M H env old prior mode fuel decl raw q out result).
Local Abbreviation presentations:=(StoredPresentationVisibility.presentations C M H(passEnv q)(em_cval first)
  (SourceSignedContext.recorded C M H _ _ _ signed)).
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H(em_cval first)presentations).
Theorem views:forall n,NestedContextReindex.indView(Env_find(passEnv q)n)=NestedContextReindex.indView(Env_find envC n).
Proof.
  intro n;pose proof(proj1(SourceConstructorContext.observations C M H env old prior mode fuel decl raw q out result)n)as same.
  rewrite(FormerLookupFacts.context_find _ _ _ _ _
    (NestedPassFacts.context _ _ _ _ _ _ _(NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result)))in same.
  exact same.
Qed.
Theorem selection:forall own n,SourceNodeList.selected own blocks(passEnv q)n=SourceNodeList.selected own blocks envC n.
Proof. exact(SourceInductiveNodeSelection.selected(passEnv q)envC blocks views). Qed.
Theorem levels:forall(own:StoredLfpDatum.Data V)t,SourceNodeRuns.Runs(CoreKnot.opsAt mode fuel)(passEnv q)ctx t->
  SourceNodeList.levelParams(passEnv q)(keyName(SourcePosTree.key t))=SourceNodeList.levelParams envC(keyName(SourcePosTree.key t)).
Proof.
  intros own t run.
  destruct(SourceCanonicalNodeGroup.selected C M H(passEnv q)ctx(em_cval first)own presentations
    (SourceSignedContext.coverage C M H _ _ _ signed)_ t run)as[selected rest].
  exact(SourceInductiveNodeSelection.level_names(passEnv q)envC blocks views _ _ selected).
Qed.
End Constructed.
End SourceConstructedNodeData.
Print Assumptions SourceConstructedNodeData.levels.
