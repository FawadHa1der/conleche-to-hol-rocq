(** All-record immediate installation at equal views, using the actual
    general inductive installer and complete cached knot. *)
From ConLeche Require Import Syntax SourceDiagnosticComplete SourceIndex SourceIndexTwin SourcePushedFrom SourceDiagnosticImmediate SourceDiagnosticBlockTail
 SourceDiagnosticPointwise SourceDiagnosticRelRun SourceDiagnosticViewKnot SourceDiagnosticViewDeclarations SourceDiagnosticTwinBasis SourceDiagnosticTwinQuotient
 SourceDiagnosticTwinAxiom SourceDiagnosticTwinReduce SourceDiagnosticTwinNatDefinition SourceDiagnosticTwinBlock.
Unset Implicit Arguments.
Module SourceDiagnosticTwinImmediate.
Theorem shapeless_formers p q a b block:SourceDiagnosticPointwise.Calls p q->
 (forall n,SourceIndex.find a n=SourceIndex.find b n)->
 SourceDiagnosticPointwise.Same(SourceDiagnosticImmediate.shapelessFormers p a block)(SourceDiagnosticImmediate.shapelessFormers q b block).
Proof.
 intros Calls Read;induction block;[apply SourceDiagnosticPointwise.reflexive|].
 cbn[SourceDiagnosticImmediate.shapelessFormers];apply SourceDiagnosticPointwise.bind_same.
 - destruct a0;try apply SourceDiagnosticPointwise.reflexive;apply SourceDiagnosticViewDeclarations.constant;assumption.
 - intro;exact IHblock.
Qed.
Theorem shapeless p q a b block:SourceDiagnosticPointwise.Calls p q->
 (forall n,SourceIndex.find a n=SourceIndex.find b n)->
 SourceDiagnosticRelRun.Rel(SourcePushedFrom.Pushed a b)(SourceDiagnosticImmediate.shapeless p a block)(SourceDiagnosticImmediate.shapeless q b block).
Proof.
 intros Calls Read;unfold SourceDiagnosticImmediate.shapeless;apply SourceDiagnosticRelRun.bind_same;
 [apply shapeless_formers;assumption|intro;apply SourceDiagnosticRelRun.error].
Qed.
Theorem check mode fuel pins a b d:SourceIndexTwin.Twin a b->
 SourceDiagnosticRelRun.Rel(SourcePushedFrom.Pushed a b)
 (SourceDiagnosticImmediate.check mode fuel pins(SourceDiagnosticBlockTail.checkBlock mode fuel)a d)
 (SourceDiagnosticImmediate.check mode fuel pins(SourceDiagnosticBlockTail.checkBlock mode fuel)b d).
Proof.
 intro Twin;pose proof(SourceIndexTwin.find a b Twin)as Read.
 pose proof(SourceDiagnosticViewKnot.knot a b Read(SourceIndexTwin.table a b Twin)fuel mode)as Calls.
 destruct d as[cv|cv value hint|cv value|cv value|kind|block np|kind cv];cbn[SourceDiagnosticImmediate.check].
 - apply SourceDiagnosticTwinAxiom.check;assumption.
 - apply SourceDiagnosticTwinNatDefinition.check;assumption.
 - apply SourceDiagnosticRelRun.error.
 - apply SourceDiagnosticTwinReduce.check;assumption.
 - apply SourceDiagnosticTwinBasis.check;exact Twin.
 - unfold SourceDiagnosticImmediate.inductive;destruct(SourcePins.SourcePins.basisPinHit block).
   + apply SourceDiagnosticTwinBasis.check;exact Twin.
   + apply SourceDiagnosticRelRun.bind_same;[apply SourceDiagnosticPointwise.reflexive|intro].
     destruct(BlockParts.InductiveBlocks.blockParts np block);[apply SourceDiagnosticTwinBlock.check;exact Twin|apply shapeless;assumption].
 - apply SourceDiagnosticTwinQuotient.check;exact Twin.
Qed.
Theorem step mode fuel pins a b d:SourceIndexTwin.Twin a b->
 SourceDiagnosticRelRun.Rel(SourcePushedFrom.Pushed a b)
 (SourceDiagnosticImmediate.step mode fuel pins(SourceDiagnosticBlockTail.checkBlock mode fuel)a d)
 (SourceDiagnosticImmediate.step mode fuel pins(SourceDiagnosticBlockTail.checkBlock mode fuel)b d).
Proof.
 intro Twin;unfold SourceDiagnosticImmediate.step;apply SourceDiagnosticRelRun.bind_same;
 [apply SourceDiagnosticPointwise.reflexive|intro;apply check;exact Twin].
Qed.
Theorem complete mode fuel pins a b d:SourceIndexTwin.Twin a b->
 SourceDiagnosticRelRun.Rel(SourcePushedFrom.Pushed a b)
 (SourceDiagnosticComplete.step mode fuel pins a d)(SourceDiagnosticComplete.step mode fuel pins b d).
Proof. apply step. Qed.
End SourceDiagnosticTwinImmediate.
Print Assumptions SourceDiagnosticTwinImmediate.check.
Print Assumptions SourceDiagnosticTwinImmediate.step.
Print Assumptions SourceDiagnosticTwinImmediate.complete.
