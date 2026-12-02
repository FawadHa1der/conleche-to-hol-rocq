(** Typed stop/statistics histories remain valid after adding the real
    locked scheduler read; that read changes only scheduler caller state. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeReadMachine SourceParallelRuntimeReferences
 SourceParallelCallerMachine SourceTypedRefHistory SourceTypedRefProtocol SourceStats.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelReadReferences.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem stop_one before after:
 SourceParallelRuntimeReadMachine.Step T mode fuel pins ds hash parts base gate jobs before after->
 SourceParallelCallerMachine.stop T after=SourceParallelCallerMachine.stop T before \/ exists event,
 SourceTypedRefHistory.Step bool unit(SourceParallelCallerMachine.stop T before)event(SourceParallelCallerMachine.stop T after).
Proof.
 intro Run;destruct Run as[before after Actual|owner before after value Held Read].
 - exact(SourceParallelRuntimeReferences.stop_one T mode fuel pins ds hash parts base gate jobs _ _ Actual).
 - destruct Read as[caller[Call After]];subst after;left;reflexivity.
Qed.
Theorem stop_history before visits after:
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after->
 exists events,SourceTypedRefHistory.Runs bool unit(SourceParallelCallerMachine.stop T before)events(SourceParallelCallerMachine.stop T after).
Proof.
 intro Run;induction Run;[exists[];constructor|].
 destruct IHRun as[tail Rest];destruct(stop_one _ _ H)as[Same|[event First]].
 - exists tail;rewrite<-Same;exact Rest.
 - exists(event::tail);eapply SourceTypedRefHistory.more;[exact First|exact Rest].
Qed.
Theorem stop_initialized stride programs visits after:
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)visits after->
 exists value,SourceTypedRefProtocol.Good value(SourceParallelCallerMachine.stop T after).
Proof.
 intro Run;destruct(stop_history _ _ _ Run)as[events History].
 change(SourceTypedRefHistory.Runs bool unit(@SourceTypedRefProtocol.initial bool unit false)events(SourceParallelCallerMachine.stop T after))in History.
 destruct(SourceTypedRefHistory.initialized bool unit false events _ History)as[value[Observed Good]];exists value;exact Good.
Qed.
Theorem self_one before after:
 SourceParallelRuntimeReadMachine.Step T mode fuel pins ds hash parts base gate jobs before after->
 SourceParallelCallerMachine.self T after=SourceParallelCallerMachine.self T before \/ exists event,
 SourceTypedRefHistory.Step SourceStats.WStats unit(SourceParallelCallerMachine.self T before)event(SourceParallelCallerMachine.self T after).
Proof.
 intro Run;destruct Run as[before after Actual|owner before after value Held Read].
 - exact(SourceParallelRuntimeReferences.self_one T mode fuel pins ds hash parts base gate jobs _ _ Actual).
 - destruct Read as[caller[Call After]];subst after;left;reflexivity.
Qed.
Theorem self_history before visits after:
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after->
 exists events,SourceTypedRefHistory.Runs SourceStats.WStats unit(SourceParallelCallerMachine.self T before)events(SourceParallelCallerMachine.self T after).
Proof.
 intro Run;induction Run;[exists[];constructor|].
 destruct IHRun as[tail Rest];destruct(self_one _ _ H)as[Same|[event First]].
 - exists tail;rewrite<-Same;exact Rest.
 - exists(event::tail);eapply SourceTypedRefHistory.more;[exact First|exact Rest].
Qed.
Theorem self_initialized stride programs visits after:
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)visits after->
 exists value,SourceTypedRefProtocol.Good value(SourceParallelCallerMachine.self T after).
Proof.
 intro Run;destruct(self_history _ _ _ Run)as[events History].
 change(SourceTypedRefHistory.Runs SourceStats.WStats unit(@SourceTypedRefProtocol.initial SourceStats.WStats unit SourceStats.empty)events(SourceParallelCallerMachine.self T after))in History.
 destruct(SourceTypedRefHistory.initialized SourceStats.WStats unit SourceStats.empty events _ History)as[value[Observed Good]];exists value;exact Good.
Qed.
Theorem counters_one before after:
 SourceParallelRuntimeReadMachine.Step T mode fuel pins ds hash parts base gate jobs before after->
 SourceParallelCallerMachine.counters T after=SourceParallelCallerMachine.counters T before \/ exists event,
 SourceTypedRefHistory.Step (list nat) unit(SourceParallelCallerMachine.counters T before)event(SourceParallelCallerMachine.counters T after).
Proof.
 intro Run;destruct Run as[before after Actual|owner before after value Held Read].
 - exact(SourceParallelRuntimeReferences.counters_one T mode fuel pins ds hash parts base gate jobs _ _ Actual).
 - destruct Read as[caller[Call After]];subst after;left;reflexivity.
Qed.
Theorem counters_history before visits after:
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after->
 exists events,SourceTypedRefHistory.Runs (list nat) unit(SourceParallelCallerMachine.counters T before)events(SourceParallelCallerMachine.counters T after).
Proof.
 intro Run;induction Run;[exists[];constructor|].
 destruct IHRun as[tail Rest];destruct(counters_one _ _ H)as[Same|[event First]].
 - exists tail;rewrite<-Same;exact Rest.
 - exists(event::tail);eapply SourceTypedRefHistory.more;[exact First|exact Rest].
Qed.
Theorem counters_initialized stride programs visits after:
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)visits after->
 exists value,SourceTypedRefProtocol.Good value(SourceParallelCallerMachine.counters T after).
Proof.
 intro Run;destruct(counters_history _ _ _ Run)as[events History].
 change(SourceTypedRefHistory.Runs (list nat) unit(@SourceTypedRefProtocol.initial (list nat) unit (repeat 0 4))events(SourceParallelCallerMachine.counters T after))in History.
 destruct(SourceTypedRefHistory.initialized (list nat) unit (repeat 0 4) events _ History)as[value[Observed Good]];exists value;exact Good.
Qed.
End Program.
End SourceParallelReadReferences.
Print Assumptions SourceParallelReadReferences.stop_initialized.
Print Assumptions SourceParallelReadReferences.self_initialized.
Print Assumptions SourceParallelReadReferences.counters_initialized.
