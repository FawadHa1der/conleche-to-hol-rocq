(** Every accepted block constructs its persistent foundation, including
    the runtime evidence for all own and auxiliary recursors. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  HoleAcc BlockParts BlockInstall BlockPositivity BlockTail BlockRecursor BlockRecCheck
  CoreKnot BlockHoleFacts NestedPassFacts NestedConstructorConstruction NestedConstructedFields
  SourceSignedFoundation SourceCapableFoundation SourceRecursorWitness SourceModelExtension
  SourceConstructedRecursorEvidence NestedCapableFoundation.
Import ListNotations.
Unset Implicit Arguments.
Module NestedCompleteFoundation.
Import BlockInstallation BlockPositivity UniformBlockInstall BlockRecursors GeneratedRecursorCheck.
Section Construction.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)
  (decl:list ConstantInfo)(raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Variable prior:SourceCapableFoundation.State C M H env old.
Local Definition signed:=SourceCapableFoundation.signed C M H env old prior.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis accepted:checkBlock(CoreKnot.opsAt mode fuel)env decl raw=ret out.
Hypothesis pass:checkBlockPass(CoreKnot.opsAt mode fuel)env raw(InductiveBlocks.blockRawRec raw)=ret q.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem model:exists next:EnvModel out,inhabited(SourceCapableFoundation.State C M H out next)/\
  SourceModelExtension.Holds env(em_cval old)out(em_cval next).
Proof.
  destruct(NestedConstructorConstruction.constructed C M H TupleExt TreeMeta OccChoice env old signed
    mode fuel sourceNp decl raw out shape verified accepted q pass)as[result _].
  pose proof(NestedConstructorConstruction.tail C M H env old mode fuel decl raw q out result)as tail.
  destruct(checkBlockTail_run _ _ _ _ tail)as[rows[recs[indices[generated tables]]]].
  pose proof(NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result)as source.
  pose proof(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _
    (NestedPassFacts.context _ _ _ _ _ _ _ source)))))as count.
  rewrite <-count in generated.
  destruct(SourceRecursorWitness.extract _ _ _ _ _ _ _ _ _ _ _ generated)as[g[pre[gens facts]]].
  pose(base:=fun _:nat=>P.empty C M).
  pose(next:=SourceConstructedRecursorEvidence.model C M H env old signed mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta recs g pre gens facts base generated).
  pose proof(SourceConstructedRecursorEvidence.growth C M H env old signed mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta recs g pre gens facts base generated)as growth.
  exists next;split.
  - constructor;exact(NestedCapableFoundation.installed C M H env old mode fuel sourceNp decl raw q out result
      next growth shape prior verified OccChoice TupleExt TreeMeta
      (SourceConstructedRecursorEvidence.installed C M H env old signed mode fuel sourceNp decl raw q out result
        shape verified TupleExt OccChoice TreeMeta recs g pre gens facts base generated
        (SourceCapableFoundation.capabilities C M H env old prior))).
  - exact(NestedConstructedFields.old_extension C M H env old mode fuel decl raw q out result next growth).
Qed.
End Construction.
End NestedCompleteFoundation.
Print Assumptions NestedCompleteFoundation.model.
