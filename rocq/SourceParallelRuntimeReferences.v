(** Private statistics and stop references execute in the same runtime.
    Their protocol histories are derived from the common trace, and actual
    typed-reference calls lift back into it without changing other objects.
    Source PCs must establish caller availability and choose each request. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceTypedRefHistory SourceTypedRefProtocol SourceTypedRefGetCall SourceTypedRefSwapCall SourceTypedRefModifyCall SourceStats.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelRuntimeReferences.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition self_changed s out:=SourceParallelCallerMachine.state T(SourceParallelCallerMachine.caller T s)(SourceParallelCallerMachine.live T s)(SourceParallelCallerMachine.stop T s)out(SourceParallelCallerMachine.counters T s).
Lemma self_same s:self_changed s(SourceParallelCallerMachine.self T s)=s.
Proof. destruct s;reflexivity. Qed.
Theorem self_lift before events after:SourceTypedRefHistory.Runs SourceStats.WStats unit before events after->forall s,SourceParallelCallerMachine.self T s=before->exists visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs s visits(self_changed s after).
Proof.
 intro Run;induction Run as[before|before event middle events after First Rest IH];intros s Reference.
 - rewrite<-Reference,self_same;exists[s];constructor.
 - destruct(IH(self_changed s middle)eq_refl)as[visits Tail];exists(s::visits);eapply SourceParallelRuntimeMachine.more.
   + apply SourceParallelRuntimeMachine.primitive;eapply SourceParallelCallerMachine.self_stats;rewrite Reference;exact First.
   + exact Tail.
Qed.
Theorem self_one before after:SourceParallelRuntimeMachine.Step T mode fuel pins ds hash parts base gate jobs before after->
 SourceParallelCallerMachine.self T after=SourceParallelCallerMachine.self T before \/ exists event,SourceTypedRefHistory.Step SourceStats.WStats unit(SourceParallelCallerMachine.self T before)event(SourceParallelCallerMachine.self T after).
Proof.
 intro Run;destruct Run as[s out Actual|s owner value code Returned];[destruct Actual;try(left;reflexivity);right;eexists;exact H|left;reflexivity].
Qed.
Theorem self_history before visits after:SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after->
 exists events,SourceTypedRefHistory.Runs SourceStats.WStats unit(SourceParallelCallerMachine.self T before)events(SourceParallelCallerMachine.self T after).
Proof.
 intro Run;induction Run;[exists[];constructor|].
 destruct IHRun as[tail Rest];destruct(self_one _ _ H)as[Same|[event First]].
 - exists tail;rewrite<-Same;exact Rest.
 - exists(event::tail);eapply SourceTypedRefHistory.more;[exact First|exact Rest].
Qed.
Definition counters_changed s out:=SourceParallelCallerMachine.state T(SourceParallelCallerMachine.caller T s)(SourceParallelCallerMachine.live T s)(SourceParallelCallerMachine.stop T s)(SourceParallelCallerMachine.self T s)out.
Lemma counters_same s:counters_changed s(SourceParallelCallerMachine.counters T s)=s.
Proof. destruct s;reflexivity. Qed.
Theorem counters_lift before events after:SourceTypedRefHistory.Runs (list nat) unit before events after->forall s,SourceParallelCallerMachine.counters T s=before->exists visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs s visits(counters_changed s after).
Proof.
 intro Run;induction Run as[before|before event middle events after First Rest IH];intros s Reference.
 - rewrite<-Reference,counters_same;exists[s];constructor.
 - destruct(IH(counters_changed s middle)eq_refl)as[visits Tail];exists(s::visits);eapply SourceParallelRuntimeMachine.more.
   + apply SourceParallelRuntimeMachine.primitive;eapply SourceParallelCallerMachine.counter;rewrite Reference;exact First.
   + exact Tail.
Qed.
Theorem counters_one before after:SourceParallelRuntimeMachine.Step T mode fuel pins ds hash parts base gate jobs before after->
 SourceParallelCallerMachine.counters T after=SourceParallelCallerMachine.counters T before \/ exists event,SourceTypedRefHistory.Step (list nat) unit(SourceParallelCallerMachine.counters T before)event(SourceParallelCallerMachine.counters T after).
Proof.
 intro Run;destruct Run as[s out Actual|s owner value code Returned];[destruct Actual;try(left;reflexivity);right;eexists;exact H|left;reflexivity].
Qed.
Theorem counters_history before visits after:SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after->
 exists events,SourceTypedRefHistory.Runs (list nat) unit(SourceParallelCallerMachine.counters T before)events(SourceParallelCallerMachine.counters T after).
Proof.
 intro Run;induction Run;[exists[];constructor|].
 destruct IHRun as[tail Rest];destruct(counters_one _ _ H)as[Same|[event First]].
 - exists tail;rewrite<-Same;exact Rest.
 - exists(event::tail);eapply SourceTypedRefHistory.more;[exact First|exact Rest].
Qed.
Definition stop_changed s out:=SourceParallelCallerMachine.state T(SourceParallelCallerMachine.caller T s)(SourceParallelCallerMachine.live T s)out(SourceParallelCallerMachine.self T s)(SourceParallelCallerMachine.counters T s).
Lemma stop_same s:stop_changed s(SourceParallelCallerMachine.stop T s)=s.
Proof. destruct s;reflexivity. Qed.
Theorem stop_lift before events after:SourceTypedRefHistory.Runs bool unit before events after->forall s,SourceParallelCallerMachine.stop T s=before->exists visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs s visits(stop_changed s after).
Proof.
 intro Run;induction Run as[before|before event middle events after First Rest IH];intros s Reference.
 - rewrite<-Reference,stop_same;exists[s];constructor.
 - destruct(IH(stop_changed s middle)eq_refl)as[visits Tail];exists(s::visits);eapply SourceParallelRuntimeMachine.more.
   + apply SourceParallelRuntimeMachine.primitive;eapply SourceParallelCallerMachine.stopping;rewrite Reference;exact First.
   + exact Tail.
Qed.
Theorem stop_one before after:SourceParallelRuntimeMachine.Step T mode fuel pins ds hash parts base gate jobs before after->
 SourceParallelCallerMachine.stop T after=SourceParallelCallerMachine.stop T before \/ exists event,SourceTypedRefHistory.Step bool unit(SourceParallelCallerMachine.stop T before)event(SourceParallelCallerMachine.stop T after).
Proof.
 intro Run;destruct Run as[s out Actual|s owner value code Returned];[destruct Actual;try(left;reflexivity);right;eexists;exact H|left;reflexivity].
Qed.
Theorem stop_history before visits after:SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after->
 exists events,SourceTypedRefHistory.Runs bool unit(SourceParallelCallerMachine.stop T before)events(SourceParallelCallerMachine.stop T after).
Proof.
 intro Run;induction Run;[exists[];constructor|].
 destruct IHRun as[tail Rest];destruct(stop_one _ _ H)as[Same|[event First]].
 - exists tail;rewrite<-Same;exact Rest.
 - exists(event::tail);eapply SourceTypedRefHistory.more;[exact First|exact Rest].
Qed.
Theorem self_initialized stride programs visits after:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)visits after->
 exists value,SourceTypedRefProtocol.Good value(SourceParallelCallerMachine.self T after).
Proof.
 intro Run;destruct(self_history _ _ _ Run)as[events History].
 change(SourceTypedRefHistory.Runs SourceStats.WStats unit(@SourceTypedRefProtocol.initial SourceStats.WStats unit SourceStats.empty)events(SourceParallelCallerMachine.self T after))in History.
 destruct(SourceTypedRefHistory.initialized SourceStats.WStats unit SourceStats.empty events _ History)as[value[Observed Good]];exists value;exact Good.
Qed.
Theorem counters_initialized stride programs visits after:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)visits after->
 exists value,SourceTypedRefProtocol.Good value(SourceParallelCallerMachine.counters T after).
Proof.
 intro Run;destruct(counters_history _ _ _ Run)as[events History].
 change(SourceTypedRefHistory.Runs (list nat) unit(@SourceTypedRefProtocol.initial (list nat) unit (repeat 0 4))events(SourceParallelCallerMachine.counters T after))in History.
 destruct(SourceTypedRefHistory.initialized (list nat) unit (repeat 0 4) events _ History)as[value[Observed Good]];exists value;exact Good.
Qed.
Theorem stop_initialized stride programs visits after:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)visits after->
 exists value,SourceTypedRefProtocol.Good value(SourceParallelCallerMachine.stop T after).
Proof.
 intro Run;destruct(stop_history _ _ _ Run)as[events History].
 change(SourceTypedRefHistory.Runs bool unit(@SourceTypedRefProtocol.initial bool unit false)events(SourceParallelCallerMachine.stop T after))in History.
 destruct(SourceTypedRefHistory.initialized bool unit false events _ History)as[value[Observed Good]];exists value;exact Good.
Qed.
Theorem get_self owner before old:
 SourceTypedRefProtocol.Good old(SourceParallelCallerMachine.self T before)->SourceTypedRefGetCall.Available SourceStats.WStats unit owner(SourceParallelCallerMachine.self T before)->
 exists visits after events value,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after /\
 SourceTypedRefGetCall.Call SourceStats.WStats unit owner(SourceParallelCallerMachine.self T before)events(SourceParallelCallerMachine.self T after)value /\
 SourceTypedRefGetCall.Available SourceStats.WStats unit owner(SourceParallelCallerMachine.self T after) /\
 (exists last,SourceTypedRefProtocol.Good last(SourceParallelCallerMachine.self T after)) /\ SourceParallelCallerMachine.caller T after=SourceParallelCallerMachine.caller T before /\ SourceParallelCallerMachine.live T after=SourceParallelCallerMachine.live T before /\ SourceParallelCallerMachine.stop T after=SourceParallelCallerMachine.stop T before /\ SourceParallelCallerMachine.counters T after=SourceParallelCallerMachine.counters T before.
Proof.
 intros Good Ready;destruct(SourceTypedRefGetCall.complete SourceStats.WStats unit owner(SourceParallelCallerMachine.self T before)old Good Ready)
 as(events & out & value & Call & Bound & Available & last & Valid).
 destruct(self_lift _ _ _(SourceTypedRefGetCall.actual SourceStats.WStats unit owner _ _ _ _ Call)before eq_refl)as[visits Run].
 exists visits,(self_changed before out),events,value;split;[exact Run|split;[exact Call|split;[exact Available|split;[exists last;exact Valid|]]]].
 split;[reflexivity|split;[reflexivity|split;reflexivity]].
Qed.
Theorem set_self owner replacement before old:
 SourceTypedRefProtocol.Good old(SourceParallelCallerMachine.self T before)->SourceTypedRefGetCall.Available SourceStats.WStats unit owner(SourceParallelCallerMachine.self T before)->
 exists visits after events value,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after /\
 SourceTypedRefSwapCall.Call SourceStats.WStats unit owner replacement(SourceParallelCallerMachine.self T before)events(SourceParallelCallerMachine.self T after)value /\
 SourceTypedRefGetCall.Available SourceStats.WStats unit owner(SourceParallelCallerMachine.self T after) /\ SourceTypedRefProtocol.Good replacement(SourceParallelCallerMachine.self T after) /\
 SourceParallelCallerMachine.caller T after=SourceParallelCallerMachine.caller T before /\ SourceParallelCallerMachine.live T after=SourceParallelCallerMachine.live T before /\ SourceParallelCallerMachine.stop T after=SourceParallelCallerMachine.stop T before /\ SourceParallelCallerMachine.counters T after=SourceParallelCallerMachine.counters T before.
Proof.
 intros Good Ready;destruct(SourceTypedRefSwapCall.complete SourceStats.WStats unit owner replacement(SourceParallelCallerMachine.self T before)old Good Ready)
 as(events & out & value & Call & Bound & Available & Valid).
 destruct(self_lift _ _ _(SourceTypedRefSwapCall.actual SourceStats.WStats unit owner replacement _ _ _ _ Call)before eq_refl)as[visits Run].
 exists visits,(self_changed before out),events,value;split;[exact Run|split;[exact Call|split;[exact Available|split;[exact Valid|]]]].
 split;[reflexivity|split;[reflexivity|split;reflexivity]].
Qed.
Theorem modify_counters owner callback before old:
 SourceTypedRefProtocol.Good old(SourceParallelCallerMachine.counters T before)->SourceTypedRefGetCall.Available(list nat)unit owner(SourceParallelCallerMachine.counters T before)->
 exists visits after events value,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after /\
 SourceTypedRefModifyCall.Call(list nat)unit owner callback(SourceParallelCallerMachine.counters T before)events(SourceParallelCallerMachine.counters T after)value /\
 SourceTypedRefGetCall.Available(list nat)unit owner(SourceParallelCallerMachine.counters T after) /\ SourceTypedRefProtocol.Good(snd(callback value))(SourceParallelCallerMachine.counters T after) /\
 SourceParallelCallerMachine.caller T after=SourceParallelCallerMachine.caller T before /\ SourceParallelCallerMachine.live T after=SourceParallelCallerMachine.live T before /\ SourceParallelCallerMachine.stop T after=SourceParallelCallerMachine.stop T before /\ SourceParallelCallerMachine.self T after=SourceParallelCallerMachine.self T before.
Proof.
 intros Good Ready;destruct(SourceTypedRefModifyCall.complete(list nat)unit owner callback(SourceParallelCallerMachine.counters T before)old Good Ready)
 as(events & out & value & Call & Bound & Available & Valid).
 destruct(counters_lift _ _ _(SourceTypedRefModifyCall.history(list nat)unit owner callback _ _ _ _ Call)before eq_refl)as[visits Run].
 exists visits,(counters_changed before out),events,value;split;[exact Run|split;[exact Call|split;[exact Available|split;[exact Valid|]]]].
 split;[reflexivity|split;[reflexivity|split;reflexivity]].
Qed.
End Program.
End SourceParallelRuntimeReferences.
