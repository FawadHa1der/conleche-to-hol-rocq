(** Reference calls and their actual linearization events in the selected
    stop/wait control. A stop reply is retained in ReadTrue/ReadFalse
    before the branch is executed. The count test uses the actual returned
    natural, rather than an independently supplied zero-test result.
    Other count callers are deliberately overapproximated here. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceSchedulerStopWaitState SourceSchedulerStopWaitProtocol.
Unset Implicit Arguments.
Module SourceSchedulerStopWaitRefExecution.
Module S:=SourceSchedulerStopWaitState.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module C:=SourceSchedulerStopWaitProtocol.
Inductive Step(w n:nat):S.State->S.State->Prop:=
 |stop_get:forall s who out,(who=w->S.worker s=C.ReadStop)->
   H.invoke bool unit who H.Get(S.stop s)=Some out->
   Step w n s(S.with_stop s out(S.flag s)(S.worker s)(S.notifier s))
 |stop_set:forall s out,S.notifier s=C.Store->
   H.invoke bool unit n(H.Swap true)(S.stop s)=Some out->
   Step w n s(S.with_stop s out(S.flag s)(S.worker s)(S.notifier s))
 |stop_silent:forall s who out,P.tick who(S.stop s)=Some(out,P.Silent)->
   Step w n s(S.with_stop s out(S.flag s)(S.worker s)(S.notifier s))
 |stop_worker:forall s out value,S.worker s=C.ReadStop->
   P.tick w(S.stop s)=Some(out,P.Read w value)->
   Step w n s(S.with_stop s out(S.flag s)(if value then C.ReadTrue else C.ReadFalse)(S.notifier s))
 |stop_other:forall s who out value,who<>w->P.tick who(S.stop s)=Some(out,P.Read who value)->
   Step w n s(S.with_stop s out(S.flag s)(S.worker s)(S.notifier s))
 |stop_store:forall s out old,S.notifier s=C.Store->
   P.tick n(S.stop s)=Some(out,P.Swapped n old true)->
   Step w n s(S.with_stop s out true(S.worker s)C.AcquireSignal)
 |count_get:forall s out,S.worker s=C.ReadCount->
   H.invoke nat unit w H.Get(S.count s)=Some out->
   Step w n s(S.with_count s out(S.worker s))
 |count_call:forall s who op out,who<>w->H.invoke nat unit who op(S.count s)=Some out->
   Step w n s(S.with_count s out(S.worker s))
 |count_silent:forall s out,P.tick w(S.count s)=Some(out,P.Silent)->
   Step w n s(S.with_count s out(S.worker s))
 |count_worker:forall s out value,S.worker s=C.ReadCount->
   P.tick w(S.count s)=Some(out,P.Read w value)->
   Step w n s(S.with_count s out(if value=?0 then C.Wait else C.Unlock))
 |count_other:forall s who out event,who<>w->P.tick who(S.count s)=Some(out,event)->
   Step w n s(S.with_count s out(S.worker s)).
End SourceSchedulerStopWaitRefExecution.
