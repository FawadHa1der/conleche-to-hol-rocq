(** Bidirectional correspondence of the small control interface and
    the previously checked complete contended catch relation. Neither
    direction assumes any trace, invariant or semantic certificate. *)
From ConLeche Require Import Syntax SourceParallelCommitCatchProgram SourceParallelRuntimeCommitStopControl.
Unset Implicit Arguments.
Module SourceParallelCommitCatchEquivalence.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner stride total t0:nat).
Theorem exact program before events after calls result:
 SourceParallelCommitCatchProgram.Run mode fuel pins ds hash parts base gate jobs owner stride total t0
 program before events after calls result <->
 SourceParallelRuntimeCommitStopControl.Run mode fuel pins ds hash parts base gate jobs owner stride total t0
 program before events after calls result.
Proof.
 split;intro Actual;destruct Actual.
 - apply SourceParallelRuntimeCommitStopControl.normal;exact H.
 - eapply SourceParallelRuntimeCommitStopControl.caught;eassumption.
 - apply SourceParallelCommitCatchProgram.normal;exact H.
 - eapply SourceParallelCommitCatchProgram.caught;eassumption.
Qed.
End Program.
End SourceParallelCommitCatchEquivalence.
