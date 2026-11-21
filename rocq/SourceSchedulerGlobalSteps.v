(** Actual indexed scheduler primitives over a single shared state.
    Counter call labels and reply slots are total ghost instrumentation;
    executable operations retain their real blocking behavior. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerGlobalState SourceSchedulerCounterCells
 SourceSchedulerLocalCursor SourceSchedulerCursorCalls SourceTypedRefProtocol SourceTypedRefHistory
 SourceInstallPublicationArray SourcePublicationFrameHistory SourceReleaseFrameLifecycle ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerGlobalSteps.
Section Payload.
Context(V:Type).
Definition replaced(s:SourceSchedulerGlobalState.State V)key cell:=SourceSchedulerGlobalState.mkState V(SourceSchedulerGlobalState.records V s)(SourceSchedulerGlobalState.frames V s)(SourceSchedulerGlobalState.cursor V s)
 (ExportRoundsSet.set SourceSchedulerCounterCells.Cell(SourceSchedulerGlobalState.counts V s)key cell)(SourceSchedulerGlobalState.publications V s)(SourceSchedulerGlobalState.issues V s).
Definition walked(s:SourceSchedulerGlobalState.State V)local:=SourceSchedulerGlobalState.mkState V(SourceSchedulerGlobalState.records V s)(SourceSchedulerGlobalState.frames V s)local(SourceSchedulerGlobalState.counts V s)(SourceSchedulerGlobalState.publications V s)(SourceSchedulerGlobalState.issues V s).
Definition published(s:SourceSchedulerGlobalState.State V)key event refs frames:=SourceSchedulerGlobalState.mkState V refs frames(SourceSchedulerGlobalState.cursor V s)(SourceSchedulerGlobalState.counts V s)(SourceSchedulerGlobalState.publications V s++[(key,event)])(SourceSchedulerGlobalState.issues V s).
Definition released(s:SourceSchedulerGlobalState.State V)parent key frames cell:=SourceSchedulerGlobalState.mkState V(SourceSchedulerGlobalState.records V s)frames(SourceSchedulerGlobalState.cursor V s)
 (ExportRoundsSet.set SourceSchedulerCounterCells.Cell(SourceSchedulerGlobalState.counts V s)key cell)(SourceSchedulerGlobalState.publications V s)((parent,key)::SourceSchedulerGlobalState.issues V s).
Definition CountEvent:Type:=(nat*SourceTypedRefProtocol.Event nat nat)%type.
Definition Receipt:Type:=(nat*(nat*bool))%type.
Inductive Step rows n:SourceSchedulerGlobalState.State V->option CountEvent->option Receipt->SourceSchedulerGlobalState.State V->Prop:=
 |publication:forall s key event refs frames,SourceInstallPublicationArray.Step V(SourceSchedulerGlobalState.records V s)(key,event)refs->
   SourcePublicationFrameHistory.activate V rows key event(SourceSchedulerGlobalState.frames V s)=Some frames->Step rows n s None None(published s key event refs frames)
 |cursor_call:forall s owner raw,SourceTypedRefHistory.invoke nat nat owner(SourceTypedRefHistory.ModifyGet(SourceSchedulerCursorCalls.claim n))(SourceSchedulerLocalCursor.reference(SourceSchedulerGlobalState.cursor V s))=Some raw->
   Step rows n s None None(walked s(SourceSchedulerLocalCursor.invoked(SourceSchedulerGlobalState.cursor V s)raw))
 |cursor_tick:forall s owner raw event,SourceTypedRefProtocol.tick owner(SourceSchedulerLocalCursor.reference(SourceSchedulerGlobalState.cursor V s))=Some(raw,event)->
   Step rows n s None None(walked s(SourceSchedulerLocalCursor.ticked(SourceSchedulerGlobalState.cursor V s)raw event))
 |cursor_take:forall s owner local key cell after,SourceSchedulerLocalCursor.consume owner(SourceSchedulerGlobalState.cursor V s)=Some(local,key)->
   nth_error(SourceSchedulerGlobalState.counts V s)key=Some cell->SourceSchedulerCounterCells.request owner(Some key)cell=Some after->
   Step rows n s(Some(key,SourceTypedRefProtocol.Silent))None(walked(replaced s key after)local)
 |cursor_skip:forall s owner,snd(SourceSchedulerLocalCursor.blocks(SourceSchedulerGlobalState.cursor V s)owner)<=fst(SourceSchedulerLocalCursor.blocks(SourceSchedulerGlobalState.cursor V s)owner)->
   Step rows n s None None(walked s(SourceSchedulerLocalCursor.skip owner(SourceSchedulerGlobalState.cursor V s)))
 |release_call:forall s owner parent key frames cell after,SourceReleaseFrameLifecycle.issue parent(SourceSchedulerGlobalState.frames V s)=Some(frames,key)->
   nth_error(SourceSchedulerGlobalState.counts V s)key=Some cell->SourceSchedulerCounterCells.request owner(Some parent)cell=Some after->
   Step rows n s(Some(key,SourceTypedRefProtocol.Silent))None(released s parent key frames after)
 |count_read:forall s owner key cell after,nth_error(SourceSchedulerGlobalState.counts V s)key=Some cell->SourceSchedulerCounterCells.request owner None cell=Some after->
   Step rows n s(Some(key,SourceTypedRefProtocol.Silent))None(replaced s key after)
 |count_tick:forall s owner key cell after event,nth_error(SourceSchedulerGlobalState.counts V s)key=Some cell->SourceSchedulerCounterCells.advance owner cell=Some(after,event)->
   Step rows n s(Some(key,event))None(replaced s key after)
 |count_receive:forall s owner key cell after index ready,nth_error(SourceSchedulerGlobalState.counts V s)key=Some cell->SourceSchedulerCounterCells.deliver owner cell=Some(after,(index,ready))->
   Step rows n s None(Some(key,(index,ready)))(replaced s key after).
Definition select(X:Type)target(event:option(nat*X)):=match event with
 |None=>None|Some(key,value)=>if Nat.eqb target key then Some value else None end.
Definition emit(X:Type)(event:option X)events:=match event with None=>events|Some value=>value::events end.
Inductive Runs rows n:SourceSchedulerGlobalState.State V->list CountEvent->list Receipt->SourceSchedulerGlobalState.State V->Prop:=
 |done:forall s,Runs rows n s[][]s
 |more:forall s event receipt mid events receipts out,Step rows n s event receipt mid->Runs rows n mid events receipts out->
   Runs rows n s(emit _ event events)(emit _ receipt receipts)out.
End Payload.
End SourceSchedulerGlobalSteps.
