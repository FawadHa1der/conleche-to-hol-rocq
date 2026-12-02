(** Ordered commit control executes the source Report/Acquire program.
    Acquisitions select all literal result branches; reports execute actual
    live reads and typed output effects. No generic runtime trace or packet
    correctness receipt is an interpreter premise. Other-task selection,
    initialization and final cleanup still require the enclosing task PCs. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseReportedProgram SourceParallelRuntimeControlledGet
 SourceParallelRuntimeControlledHeartbeat SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeMixedLive SourceParallelRuntimeAppend SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledLoop.
Module P:=SourcePromiseReportedProgram.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner stride total t0:nat).
Inductive Run:P.Program->SourceParallelCallerMachine.State SourceParallelRuntimeMixedLive.Value->Trace->
 SourceParallelCallerMachine.State SourceParallelRuntimeMixedLive.Value->list(nat*option P.V.P.Packet)->Outcome P.V.O.Outcome->Prop:=
 |returned:forall s result,Run(P.Return result)s[]s[](Normal result)
 |acquired:forall key next before mid trace after answer calls result,
 SourceParallelRuntimeControlledGet.Executed mode fuel pins ds hash parts base gate jobs owner key before mid answer->
 Run(next answer)mid trace after calls result->
 Run(P.Acquire key next)before trace after((key,answer)::calls)result
 |reported:forall position d next before prefix mid suffix after calls result,
 SourceParallelRuntimeControlledHeartbeat.Call ds stride position total d t0 owner before prefix mid(Normal tt)->
 Run next mid suffix after calls result->Run(P.Report position d next)before(prefix++suffix)after calls result
 |failed:forall position d next before trace after error,
 SourceParallelRuntimeControlledHeartbeat.Call ds stride position total d t0 owner before trace after(Fault error)->
 Run(P.Report position d next)before trace after[](Fault error).
Theorem return_inv result before trace after calls out:Run(P.Return result)before trace after calls out->
 after=before /\ trace=[] /\ calls=[] /\ out=Normal result.
Proof. intro Actual;inversion Actual;subst;repeat split;reflexivity. Qed.
Theorem acquire_inv key next before trace after calls result:Run(P.Acquire key next)before trace after calls result->
 exists mid answer tail,calls=(key,answer)::tail /\
 SourceParallelRuntimeControlledGet.Executed mode fuel pins ds hash parts base gate jobs owner key before mid answer /\
 Run(next answer)mid trace after tail result.
Proof. intro Actual;inversion Actual;subst;eexists;eexists;eexists;split;[reflexivity|split;eassumption]. Qed.
Theorem report_normal_inv position d next before trace after calls result:
 Run(P.Report position d next)before trace after calls(Normal result)->
 exists prefix mid suffix,trace=prefix++suffix /\
 SourceParallelRuntimeControlledHeartbeat.Call ds stride position total d t0 owner before prefix mid(Normal tt) /\
 Run next mid suffix after calls(Normal result).
Proof. intro Actual;inversion Actual;subst;eexists;eexists;eexists;split;[reflexivity|split;eassumption]. Qed.
Theorem actual program before trace after calls result:Run program before trace after calls result->
 forall installStride programs prefix,
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs installStride programs)prefix before->
 exists visits,SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intro Run;induction Run as[s result|key next before mid trace after answer calls result Get Rest IH|
 position d next before ioFirst mid ioLast after calls result Report Rest IH|
 position d next before trace after error Report];intros installStride programs prefix Prefix.
 - eexists;constructor.
 - destruct(SourceParallelRuntimeControlledGet.actual mode fuel pins ds hash parts base gate jobs owner key installStride programs prefix before mid answer Prefix Get)as[first First].
   destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ First)as(joined & Initialized & _).
   destruct(IH installStride programs joined Initialized)as[last Last].
   destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ First _ _ Last)as(visits & Actual & _);exists visits;exact Actual.
 - destruct(SourceParallelRuntimeControlledHeartbeat.actual mode fuel pins ds hash parts base gate jobs owner stride position total d t0 _ _ _ _ Report)as[first First].
   destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ First)as(joined & Initialized & _).
   destruct(IH installStride programs joined Initialized)as[last Last].
   destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ First _ _ Last)as(visits & Actual & _);exists visits;exact Actual.
 - exact(SourceParallelRuntimeControlledHeartbeat.actual mode fuel pins ds hash parts base gate jobs owner stride position total d t0 _ _ _ _ Report).
Qed.
End Program.
End SourceParallelRuntimeControlledLoop.
Print Assumptions SourceParallelRuntimeControlledLoop.actual.
