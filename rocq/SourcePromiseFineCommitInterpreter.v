(** Interpret the commit value program with actual acquisitions, including
    absent results. Both caller-owned references and shared effects are
    threaded. No result-of-checking premise is supplied to the interpreter. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCommitProgram SourcePromiseFineCommitState
 SourcePromiseFineFullAcquire SourcePromiseFineSchedulerExecution.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseFineCommitInterpreter.
Module C:=SourcePromiseFineCommitState.
Module S:=SourcePromiseFineSchedulerExecution.
Module P:=SourcePromiseCommitProgram.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Call key before visits after answer:=exists selfPacket t0 ts te t1,
 S.Trace mode fuel pins ds hash parts base gate jobs(C.shared before)visits(C.shared after) /\
 SourcePromiseFineFullAcquire.Call mode fuel pins ds hash parts base gate jobs key selfPacket
 (S.body(C.shared before))(C.live before)(C.self before)(C.counters before)t0 ts te t1
 (S.body(C.shared after))(C.live after)(C.self after)(C.counters after)answer.
Inductive Run:P.Program->C.State->C.State->list(option SourceDiagnosticInstallPacket.SourceDiagnosticInstallPacket.Packet)->
 SourceDiagnosticParallelCommit.SourceDiagnosticParallelCommit.Outcome->Prop:=
 |returned:forall s result,Run(P.Return result)s s[]result
 |acquired:forall key next before visits mid after answer answers result,
 Call key before visits mid answer->Run(next answer)mid after answers result->
 Run(P.Acquire key next)before after(answer::answers)result.
Theorem return_inv result before after answers out:Run(P.Return result)before after answers out->
 after=before /\ answers=[] /\ out=result.
Proof. intro Execution;inversion Execution;subst;repeat split;reflexivity. Qed.
Theorem acquire_inv key next before after answers result:Run(P.Acquire key next)before after answers result->
 exists visits mid answer tail,answers=answer::tail /\ Call key before visits mid answer /\ Run(next answer)mid after tail result.
Proof. intro Execution;inversion Execution;subst;eexists;eexists;eexists;eexists;repeat split;eassumption||reflexivity. Qed.
Theorem successful_call key before visits after packet:Call key before visits after(Some packet)->
 C.Acquire mode fuel pins ds hash parts base gate jobs key before visits after packet.
Proof. exact(fun Actual=>Actual). Qed.
End Program.
End SourcePromiseFineCommitInterpreter.
