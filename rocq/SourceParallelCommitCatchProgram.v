(** A small interface for the exact original contended catch control.
    Its constructors are copied byte-for-byte from the checked control;
    the separate equivalence module proves both directions. Keeping the
    interface separate avoids loading the old proof implementation into
    the combined primitive-foundation theorem. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeControlledLoop SourceParallelRuntimeStopControlCleanup
 SourceParallelCallerMachine SourceParallelRuntimeMixedLive SourcePromiseReportedProgram SourceIOEffects.
Import SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelCommitCatchProgram.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner stride total t0:nat).
Inductive Run(program:SourcePromiseReportedProgram.Program):
 SourceParallelCallerMachine.State SourceParallelRuntimeMixedLive.Value->SourceIOEffects.Trace->
 SourceParallelCallerMachine.State SourceParallelRuntimeMixedLive.Value->
 list(nat*option SourcePromiseReportedProgram.V.P.Packet)->
 SourceIOEffects.Outcome SourcePromiseReportedProgram.V.O.Outcome->Prop:=
 |normal:forall before events after calls result,
   SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts base gate jobs owner stride total t0
    program before events after calls(Normal result)->Run program before events after calls(Normal result)
 |caught:forall before events failed after calls error,
   SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts base gate jobs owner stride total t0
    program before events failed calls(Fault error)->
   SourceParallelRuntimeStopControlCleanup.Run SourceParallelRuntimeMixedLive.Value ds hash base gate jobs true owner failed after->
   Run program before events after calls(Fault error).
Theorem normal_loop program before events committed calls result:
 Run program before events committed calls(Normal result)->
 SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts base gate jobs owner stride total t0
 program before events committed calls(Normal result).
Proof. intro Actual;inversion Actual;subst;assumption. Qed.
End Program.
End SourceParallelCommitCatchProgram.
