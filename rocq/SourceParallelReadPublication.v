(** Derive publication semantics after actual extended-runtime prefixes.
    The reached ready phase comes from the literal publish invocation and
    the maintained record history, including prefixes with locked reads. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeReadMachine
 SourceParallelReadRecordHistory SourceParallelReadReadyResult SourcePromiseRecordHistoryInvariant
 SourcePromisePublishCall SourcePromisePublishOrigin SourceInstallPublicationArray
 SourcePromiseCallerScheduler SourcePromiseFineSchedulerExecution SourcePromiseFinePhase
 SourcePromiseFineHistory SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourceParallelReadPublication.
Module R:=SourceParallelRuntimeReadMachine.
Module M:=SourceParallelCallerMachine.
Module C:=SourcePromiseCallerScheduler.
Module S:=SourcePromiseFineSchedulerExecution.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem ready stride programs prefix before after owner key packet:
 R.Trace T mode fuel pins ds hash parts base gate jobs(M.initial T ds hash base gate jobs stride programs)prefix before->
 key<length ds->
 SourcePromisePublishCall.Runs mode fuel pins ds hash parts base gate jobs owner key packet
 (SourcePromisePublishCall.state(M.caller T before)SourcePromisePublishCall.Begin)
 (SourcePromisePublishCall.state after SourcePromisePublishCall.Done)->
 S.workers(C.shared(M.caller T before))owner=SourcePromiseFinePhase.Ready key packet.
Proof.
 intros Prefix Bound Publish.
 apply(SourcePromisePublishOrigin.ready mode fuel pins ds hash parts base gate jobs owner key packet _ _ Publish).
 destruct(SourceParallelReadRecordHistory.initialized T mode fuel pins ds hash parts base gate jobs stride programs prefix before Prefix)as[events History].
 pose proof(SourceInstallPublicationArray.length_preserved SourceParallelInstallBody.Packet _ _ _ History)as Size.
 unfold SourceInstallPublicationArray.initial in Size;rewrite repeat_length in Size.
 apply nth_error_Some;rewrite Size;exact Bound.
Qed.
Theorem exact stride programs prefix before published suffix final owner key packet:
 0<parts->
 R.Trace T mode fuel pins ds hash parts base gate jobs(M.initial T ds hash base gate jobs stride programs)prefix before->
 key<length ds->
 SourcePromisePublishCall.Runs mode fuel pins ds hash parts base gate jobs owner key packet
 (SourcePromisePublishCall.state(M.caller T before)SourcePromisePublishCall.Begin)
 (SourcePromisePublishCall.state published SourcePromisePublishCall.Done)->
 R.Trace T mode fuel pins ds hash parts base gate jobs before suffix final->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts
 (SourceParallelInstallBody.promises(S.body(C.shared(M.caller T final))))key.
Proof.
 intros Parts Prefix Bound Publish Later.
 eapply SourceParallelReadReadyResult.exact;[exact Parts|exact Prefix|exact Later|].
 exact(ready stride programs prefix before published owner key packet Prefix Bound Publish).
Qed.
End Program.
End SourceParallelReadPublication.
Print Assumptions SourceParallelReadPublication.exact.
