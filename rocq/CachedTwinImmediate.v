(** All-record immediate installation at equal views, using the actual
    general inductive installer and complete cached knot. *)
From ConLeche Require Import Syntax SourceIndex SourceIndexTwin SourcePushedFrom CachedImmediate CachedBlockTail
 CachedPointwise CachedRelRun CachedViewKnot CachedViewDeclarations CachedTwinBasis CachedTwinQuotient
 CachedTwinAxiom CachedTwinReduce CachedTwinNatDefinition CachedTwinBlock.
Unset Implicit Arguments.
Module CachedTwinImmediate.
Theorem shapeless_formers p q a b block:CachedPointwise.Calls p q->
 (forall n,SourceIndex.find a n=SourceIndex.find b n)->
 CachedPointwise.Same(CachedImmediate.shapelessFormers p a block)(CachedImmediate.shapelessFormers q b block).
Proof.
 intros Calls Read;induction block;[apply CachedPointwise.reflexive|].
 cbn[CachedImmediate.shapelessFormers];apply CachedPointwise.bind_same.
 - destruct a0;try apply CachedPointwise.reflexive;apply CachedViewDeclarations.constant;assumption.
 - intro;exact IHblock.
Qed.
Theorem shapeless p q a b block:CachedPointwise.Calls p q->
 (forall n,SourceIndex.find a n=SourceIndex.find b n)->
 CachedRelRun.Rel(SourcePushedFrom.Pushed a b)(CachedImmediate.shapeless p a block)(CachedImmediate.shapeless q b block).
Proof.
 intros Calls Read;unfold CachedImmediate.shapeless;apply CachedRelRun.bind_same;
 [apply shapeless_formers;assumption|intro;apply CachedRelRun.error].
Qed.
Theorem check mode fuel pins a b d:SourceIndexTwin.Twin a b->
 CachedRelRun.Rel(SourcePushedFrom.Pushed a b)
 (CachedImmediate.check mode fuel pins(CachedBlockTail.checkBlock mode fuel)a d)
 (CachedImmediate.check mode fuel pins(CachedBlockTail.checkBlock mode fuel)b d).
Proof.
 intro Twin;pose proof(SourceIndexTwin.find a b Twin)as Read.
 pose proof(CachedViewKnot.knot a b Read(SourceIndexTwin.table a b Twin)fuel mode)as Calls.
 destruct d as[cv|cv value hint|cv value|cv value|kind|block np|kind cv];cbn[CachedImmediate.check].
 - apply CachedTwinAxiom.check;assumption.
 - apply CachedTwinNatDefinition.check;assumption.
 - apply CachedRelRun.error.
 - apply CachedTwinReduce.check;assumption.
 - apply CachedTwinBasis.check;exact Twin.
 - unfold CachedImmediate.inductive;destruct(SourcePins.SourcePins.basisPinHit block).
   + apply CachedTwinBasis.check;exact Twin.
   + apply CachedRelRun.bind_same;[apply CachedPointwise.reflexive|intro].
     destruct(BlockParts.InductiveBlocks.blockParts np block);[apply CachedTwinBlock.check;exact Twin|apply shapeless;assumption].
 - apply CachedTwinQuotient.check;exact Twin.
Qed.
Theorem step mode fuel pins a b d:SourceIndexTwin.Twin a b->
 CachedRelRun.Rel(SourcePushedFrom.Pushed a b)
 (CachedImmediate.step mode fuel pins(CachedBlockTail.checkBlock mode fuel)a d)
 (CachedImmediate.step mode fuel pins(CachedBlockTail.checkBlock mode fuel)b d).
Proof.
 intro Twin;unfold CachedImmediate.step;apply CachedRelRun.bind_same;
 [apply CachedPointwise.reflexive|intro;apply check;exact Twin].
Qed.
End CachedTwinImmediate.
Print Assumptions CachedTwinImmediate.check.
Print Assumptions CachedTwinImmediate.step.
