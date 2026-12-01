(** Execute the heartbeat before each commit guard. A failed write or
    flush ends this interpreter immediately. Actual acquisitions retain
    their own clock evidence; the observable trace here is heartbeat IO.
    Shared effect traces still await complete source-control lowering. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseReportedProgram SourcePromiseFineCommitInterpreter SourcePromiseFineCommitState
 SourcePromiseFineSchedulerExecution SourcePromiseSelfTimed SourceParallelInstallHeartbeat SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourcePromiseFineReportedInterpreter.
Module P:=SourcePromiseReportedProgram.
Module C:=SourcePromiseFineCommitState.
Module S:=SourcePromiseFineSchedulerExecution.
Module I:=SourcePromiseFineCommitInterpreter.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs stride total t0:nat).
Definition Report position d before visits trace after result:=
 S.Trace mode fuel pins ds hash parts base gate jobs(C.shared before)visits(C.shared after) /\
 C.self after=C.self before /\ C.counters after=C.counters before /\
 SourceParallelInstallHeartbeat.Call ds stride position total d t0(SourcePromiseSelfTimed.caller(C.live before))
 (C.live before)trace(C.live after)result.
Inductive Run:P.Program->C.State->Trace->C.State->list(nat*option P.V.P.Packet)->Outcome P.V.O.Outcome->Prop:=
 |returned:forall s result,Run(P.Return result)s[]s[](Normal result)
 |acquired:forall key next before visits mid trace after answer calls result,
 I.Call mode fuel pins ds hash parts base gate jobs key before visits mid answer->
 Run(next answer)mid trace after calls result->
 Run(P.Acquire key next)before trace after((key,answer)::calls)result
 |reported:forall position d next before visits prefix mid suffix after calls result,
 Report position d before visits prefix mid(Normal tt)->Run next mid suffix after calls result->
 Run(P.Report position d next)before(prefix++suffix)after calls result
 |failed:forall position d next before visits trace after error,
 Report position d before visits trace after(Fault error)->
 Run(P.Report position d next)before trace after[](Fault error).
Theorem return_inv result before trace after calls out:Run(P.Return result)before trace after calls out->
 after=before /\ trace=[] /\ calls=[] /\ out=Normal result.
Proof. intro Actual;inversion Actual;subst;repeat split;reflexivity. Qed.
Theorem acquire_inv key next before trace after calls result:Run(P.Acquire key next)before trace after calls result->
 exists visits mid answer tail,calls=(key,answer)::tail /\
 I.Call mode fuel pins ds hash parts base gate jobs key before visits mid answer /\ Run(next answer)mid trace after tail result.
Proof. intro Actual;inversion Actual;subst;eexists;eexists;eexists;eexists;split;[reflexivity|split;eassumption]. Qed.
Theorem report_normal_inv position d next before trace after calls result:
 Run(P.Report position d next)before trace after calls(Normal result)->
 exists visits prefix mid suffix,trace=prefix++suffix /\ Report position d before visits prefix mid(Normal tt) /\
 Run next mid suffix after calls(Normal result).
Proof. intro Actual;inversion Actual;subst;eexists;eexists;eexists;eexists;split;[reflexivity|split;eassumption]. Qed.
End Program.
End SourcePromiseFineReportedInterpreter.
