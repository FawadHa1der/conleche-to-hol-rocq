(** Actual former installation returns the same normalized metadata and
    an explicit shared push history, or the same error/cache behavior. *)
From ConLeche Require Import Syntax SourceDiagnosticBlockOps BlockParts SourceIndex SourcePushedFrom SourceBlockDeltas
 SourceDiagnosticBlockFormers SourceDiagnosticPointwise SourceDiagnosticRelRun SourceDiagnosticViewBlockOps SourceDiagnosticViewFormerChecks.
Unset Implicit Arguments.
Module SourceDiagnosticTwinBlockInds.
Definition Related a b(x y:SourceIndex.Indexed*(list ConstantVal*InductiveBlocks.BlockShape)):=
 SourcePushedFrom.Pushed a b(fst x)(fst y)/\snd x=snd y.
Theorem check p q a b shape isRec:SourceDiagnosticViewBlockOps.Equal p q->
 (forall n,SourceIndex.find a n=SourceIndex.find b n)->
 SourceDiagnosticRelRun.Rel(Related a b)(SourceDiagnosticBlockFormers.checkBlockInds p a shape isRec)
 (SourceDiagnosticBlockFormers.checkBlockInds q b shape isRec).
Proof.
 intros Ops Read;unfold SourceDiagnosticBlockFormers.checkBlockInds;destruct(InductiveBlocks.bs_members shape)as[|ms rest];[apply SourceDiagnosticRelRun.error|].
 apply SourceDiagnosticRelRun.bind_same;[apply SourceDiagnosticViewFormerChecks.block;assumption|intro].
 apply SourceDiagnosticRelRun.bind_same;[apply SourceDiagnosticViewFormerChecks.blocks;assumption|intro].
 apply SourceDiagnosticRelRun.bind_same;[apply SourceDiagnosticViewFormerChecks.agree;exact Ops|intro].
 apply SourceDiagnosticRelRun.pure;split;[apply SourceBlockDeltas.former_pushed|reflexivity].
Qed.
End SourceDiagnosticTwinBlockInds.
Print Assumptions SourceDiagnosticTwinBlockInds.check.
