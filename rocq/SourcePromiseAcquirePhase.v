(** Reading or claiming a record never changes the caller's worker phase,
    even when permitted foreign workers and physical ticks interleave. *)
From ConLeche Require Import Syntax SourcePromiseAcquirePrelude SourcePromiseRecordCallerState
 SourcePromiseCallerScheduler SourcePromiseFineSchedulerExecution.
Unset Implicit Arguments.
Module SourcePromiseAcquirePhase.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Definition phase s:=SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourcePromiseAcquirePrelude.machine s))owner.
Theorem one before after:SourcePromiseAcquirePrelude.Step mode fuel pins ds hash parts base gate jobs owner key before after->phase after=phase before.
Proof.
 intro Run;destruct Run;try reflexivity;exact(SourcePromiseRecordCallerState.phase_one mode fuel pins ds hash parts base gate jobs owner key _ _ H).
Qed.
Theorem history before after:SourcePromiseAcquirePrelude.Runs mode fuel pins ds hash parts base gate jobs owner key before after->phase after=phase before.
Proof. intro Run;induction Run;[reflexivity|rewrite IHRun;eapply one;exact H]. Qed.
End Program.
End SourcePromiseAcquirePhase.
Print Assumptions SourcePromiseAcquirePhase.history.
