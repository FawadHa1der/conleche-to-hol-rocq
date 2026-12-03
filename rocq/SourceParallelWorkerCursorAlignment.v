(** Uncompiled draft. The cursor block changes at the physical Modify
    release, before CursorWaiting consumes its returned key. Thus the
    outer low/high equality is phase-sensitive, not a constant frame. *)
From Stdlib Require Import Lists.List.
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import Syntax.
From ConLeche Require Import SourceTypedRefProtocol.
From ConLeche Require Import SourceTypedRefHistory.
From ConLeche Require Import SourceTypedRefThreadFrames.
From ConLeche Require Import SourceSchedulerCursorCalls.
From ConLeche Require Import SourceSchedulerLocalCursor.
From ConLeche Require Import SourceSchedulerBlockOwnership.
From ConLeche Require Import SourceSchedulerCursorBranches.
From ConLeche Require Import SourceParallelWorkerClaimMachine.
From ConLeche Require Import SourceParallelWorkerClaimAllocation.
From ConLeche Require Import SourceParallelInstallSpawnPrefix.
From ConLeche Require Import SourceParallelCallerMachine.
From ConLeche Require Import SourceParallelInstallBody.
From ConLeche Require Import SourcePromiseSelectedQueuePrimitives.
From ConLeche Require Import SourcePromiseSelectedCursorPrimitives.
From ConLeche Require Import SourcePromiseConcreteRecordStep.
From ConLeche Require Import SourceSchedulerQueueActorCursorEntry.
From ConLeche Require Import SourceSchedulerQueueGlobalFrame.
From ConLeche Require Import SourceSchedulerQueueActorState.
From ConLeche Require Import SourceParallelInstallTaskOrigins.
From ConLeche Require Import SourceStats.
From ConLeche Require Import SourceDeferredBase.
From ConLeche Require Import SourceSchedulerGlobalState.
Unset Implicit Arguments.
Module SourceParallelWorkerCursorAlignment.
Definition InFlight n cursor actor low high:=
 (SourceTypedRefProtocol.threads(SourceSchedulerLocalCursor.reference cursor)actor=
   SourceTypedRefProtocol.WaitingModify(SourceSchedulerCursorCalls.claim n) /\
  SourceSchedulerLocalCursor.blocks cursor actor=(low,high)) \/
 (exists value,SourceTypedRefProtocol.threads(SourceSchedulerLocalCursor.reference cursor)actor=
   SourceTypedRefProtocol.HeldModify(SourceSchedulerCursorCalls.claim n)value /\
  SourceSchedulerLocalCursor.blocks cursor actor=(low,high)) \/
 (exists value,SourceTypedRefProtocol.threads(SourceSchedulerLocalCursor.reference cursor)actor=
   SourceTypedRefProtocol.Returned(inr value) /\
  SourceSchedulerLocalCursor.blocks cursor actor=(value,SourceSchedulerCursorCalls.next n value)).
Definition Frame before after observer:=
 SourceSchedulerLocalCursor.blocks after observer=SourceSchedulerLocalCursor.blocks before observer /\
 SourceTypedRefProtocol.threads(SourceSchedulerLocalCursor.reference after)observer=
 SourceTypedRefProtocol.threads(SourceSchedulerLocalCursor.reference before)observer.
Lemma frame_refl cursor observer:Frame cursor cursor observer.
Proof. split;reflexivity. Qed.
Lemma inflight_frame n before after actor low high:
 Frame before after actor->InFlight n before actor low high->InFlight n after actor low high.
Proof.
 intros[Blocks Threads]Before;unfold InFlight in *;rewrite Blocks,Threads;exact Before.
Qed.
Theorem invoked n cursor actor low high raw:
 SourceSchedulerLocalCursor.blocks cursor actor=(low,high)->
 SourceTypedRefHistory.invoke nat nat actor(SourceTypedRefHistory.ModifyGet(SourceSchedulerCursorCalls.claim n))
  (SourceSchedulerLocalCursor.reference cursor)=Some raw->
 InFlight n(SourceSchedulerLocalCursor.invoked cursor raw)actor low high.
Proof.
 intros Blocks Invoke;left;split;[|exact Blocks].
 exact(SourceTypedRefThreadFrames.invoke_owner nat nat(SourceSchedulerLocalCursor.reference cursor)actor
  (SourceTypedRefHistory.ModifyGet(SourceSchedulerCursorCalls.claim n))raw Invoke).
Qed.
Theorem ticked n cursor actor low high raw event:
 InFlight n cursor actor low high->
 SourceTypedRefProtocol.tick actor(SourceSchedulerLocalCursor.reference cursor)=Some(raw,event)->
 InFlight n(SourceSchedulerLocalCursor.ticked cursor raw event)actor low high.
Proof.
 intros[[Phase Blocks]|[[value[Phase Blocks]]|[value[Phase Blocks]]]]Tick.
 - unfold SourceTypedRefProtocol.tick in Tick;rewrite Phase in Tick.
   destruct(SourceTypedRefProtocol.cell(SourceSchedulerLocalCursor.reference cursor))as[value|]eqn:Cell.
   + injection Tick as Raw Event;subst raw event;right;left;exists value;split.
     * cbn[SourceSchedulerLocalCursor.ticked SourceSchedulerLocalCursor.invoked SourceSchedulerLocalCursor.reference SourceTypedRefProtocol.threads];apply SourceTypedRefProtocol.same.
     * exact Blocks.
   + injection Tick as Raw Event;subst raw event;left;split;[exact Phase|exact Blocks].
 - unfold SourceTypedRefProtocol.tick in Tick;rewrite Phase in Tick.
   cbn[SourceSchedulerCursorCalls.claim fst snd]in Tick.
   injection Tick as Raw Event;subst raw event;right;right;exists value;split.
   + cbn[SourceSchedulerLocalCursor.ticked SourceSchedulerLocalCursor.reference SourceTypedRefProtocol.threads];apply SourceTypedRefProtocol.same.
   + cbn[SourceSchedulerLocalCursor.ticked SourceSchedulerLocalCursor.blocks];apply SourceSchedulerBlockOwnership.same.
 - unfold SourceTypedRefProtocol.tick in Tick;rewrite Phase in Tick;discriminate.
Qed.
Theorem replied n cursor actor low high key:
 InFlight n cursor actor low high->
 SourceTypedRefProtocol.threads(SourceSchedulerLocalCursor.reference cursor)actor=SourceTypedRefProtocol.Returned(inr key)->
 SourceSchedulerLocalCursor.blocks cursor actor=(key,SourceSchedulerCursorCalls.next n key).
Proof.
 intros[[Phase Blocks]|[[value[Phase Blocks]]|[value[Phase Blocks]]]]Reply;
 rewrite Phase in Reply;try discriminate.
 injection Reply as Equal;subst value;exact Blocks.
Qed.
Theorem invoked_other n cursor actor raw observer:
 SourceTypedRefHistory.invoke nat nat actor(SourceTypedRefHistory.ModifyGet(SourceSchedulerCursorCalls.claim n))
  (SourceSchedulerLocalCursor.reference cursor)=Some raw->observer<>actor->
 Frame cursor(SourceSchedulerLocalCursor.invoked cursor raw)observer.
Proof.
 intros Invoke Different;split;[reflexivity|].
 eapply SourceTypedRefThreadFrames.invoke_other;[exact Invoke|exact Different].
Qed.
Theorem ticked_other cursor actor raw event observer:
 SourceTypedRefProtocol.tick actor(SourceSchedulerLocalCursor.reference cursor)=Some(raw,event)->observer<>actor->
 Frame cursor(SourceSchedulerLocalCursor.ticked cursor raw event)observer.
Proof.
 intros Tick Different;split.
 - destruct event as[|who value|who old answer value|who old value];try reflexivity.
   pose proof(proj1(SourceTypedRefThreadFrames.modify_reply nat nat _ _ _ _ _ _ _ Tick))as Equal;subst who.
   cbn[SourceSchedulerLocalCursor.ticked SourceSchedulerLocalCursor.blocks];apply SourceSchedulerBlockOwnership.read_other;exact Different.
 - change(SourceTypedRefProtocol.threads(SourceSchedulerLocalCursor.reference
    (SourceSchedulerLocalCursor.ticked cursor raw event))observer=
    SourceTypedRefProtocol.threads(SourceSchedulerLocalCursor.reference cursor)observer).
   assert(Reference:SourceSchedulerLocalCursor.reference(SourceSchedulerLocalCursor.ticked cursor raw event)=raw)
    by(destruct event;reflexivity).
   rewrite Reference;eapply SourceTypedRefThreadFrames.tick_other;[exact Tick|exact Different].
Qed.
Theorem consumed cursor actor local key low high:
 SourceSchedulerLocalCursor.blocks cursor actor=(low,high)->
 SourceSchedulerLocalCursor.consume actor cursor=Some(local,key)->
 key=low /\ SourceSchedulerLocalCursor.blocks local actor=(S low,high) /\
 forall observer,observer<>actor->Frame cursor local observer.
Proof.
 intros Blocks Take;unfold SourceSchedulerLocalCursor.consume in Take;rewrite Blocks in Take.
 destruct(low<?high);[|discriminate];injection Take as Local Key;subst local key.
 split;[reflexivity|split;[cbn[SourceSchedulerLocalCursor.blocks];apply SourceSchedulerBlockOwnership.same|]].
 intros observer Different;split;[cbn[SourceSchedulerLocalCursor.blocks];apply SourceSchedulerBlockOwnership.read_other;exact Different|reflexivity].
Qed.
Theorem skipped cursor actor low high:
 SourceSchedulerLocalCursor.blocks cursor actor=(low,high)->
 SourceSchedulerLocalCursor.blocks(SourceSchedulerLocalCursor.skip actor cursor)actor=(S low,high) /\
 forall observer,observer<>actor->Frame cursor(SourceSchedulerLocalCursor.skip actor cursor)observer.
Proof.
 intro Blocks;unfold SourceSchedulerLocalCursor.skip;rewrite Blocks.
 split;[cbn[SourceSchedulerLocalCursor.blocks];apply SourceSchedulerBlockOwnership.same|].
 intros observer Different;split;[cbn[SourceSchedulerLocalCursor.blocks];apply SourceSchedulerBlockOwnership.read_other;exact Different|reflexivity].
Qed.
Definition Matches n cursor actor pc:=match pc with
 |SourceParallelWorkerClaimMachine.CursorWaiting _ low high=>InFlight n cursor actor low high
 |SourceParallelWorkerClaimMachine.CursorSelected _ low high key=>low=key /\ SourceSchedulerLocalCursor.blocks cursor actor=(low,high)
 |SourceParallelWorkerClaimMachine.Loop _ _ low high
 |SourceParallelWorkerClaimMachine.TakeBegin _ _ low high _
 |SourceParallelWorkerClaimMachine.TakeWaiting _ _ low high _
 |SourceParallelWorkerClaimMachine.TakeReply _ _ low high _ _
 |SourceParallelWorkerClaimMachine.StopBegin _ low high
 |SourceParallelWorkerClaimMachine.StopWaiting _ low high
 |SourceParallelWorkerClaimMachine.PopBoundary _ low high
 |SourceParallelWorkerClaimMachine.PopRunning _ low high
 |SourceParallelWorkerClaimMachine.CursorBoundary _ low high
 |SourceParallelWorkerClaimMachine.CountWaiting _ low high _
 |SourceParallelWorkerClaimMachine.WaitBoundary _ low high
 |SourceParallelWorkerClaimMachine.InstallBoundary _ _ low high _
 |SourceParallelWorkerClaimMachine.Returning _ low high=>SourceSchedulerLocalCursor.blocks cursor actor=(low,high)
 end.
Definition Entry n cursor actor value:=match value with
 |None=>SourceSchedulerLocalCursor.blocks cursor actor=(0,0)
 |Some task=>Matches n cursor actor(SourceParallelWorkerClaimMachine.workerPC task)end.
Definition Tracked n s:=forall actor,Entry n(SourceParallelWorkerClaimMachine.cursor s)actor
 (SourceParallelWorkerClaimMachine.workers s actor).
Lemma entry_frame n before after actor value:Frame before after actor->
 Entry n before actor value->Entry n after actor value.
Proof.
 intros[Blocks Threads];destruct value as[[birth pc]|];[destruct pc|];
 cbn[Entry Matches SourceParallelWorkerClaimMachine.workerPC];try(rewrite Blocks;exact(fun Before=>Before)).
 unfold InFlight;rewrite Blocks,Threads;exact(fun Before=>Before).
Qed.
Theorem initial ds hash base gate jobs stride programs:
 Tracked(length ds)(SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs).
Proof. intro actor;reflexivity. Qed.
Lemma updated n s actor birth next runtime:
 Tracked n s->
 Matches n(SourceParallelWorkerClaimMachine.cursor(SourceParallelWorkerClaimMachine.updated s actor
  (SourceParallelWorkerClaimMachine.task birth next)runtime))actor next->
 (forall observer,observer<>actor->Frame(SourceParallelWorkerClaimMachine.cursor s)
  (SourceParallelWorkerClaimMachine.cursor(SourceParallelWorkerClaimMachine.updated s actor
   (SourceParallelWorkerClaimMachine.task birth next)runtime))observer)->
 Tracked n(SourceParallelWorkerClaimMachine.updated s actor(SourceParallelWorkerClaimMachine.task birth next)runtime).
Proof.
 intros Before Own Others observer.
 change(Entry n(SourceParallelWorkerClaimMachine.cursor(SourceParallelWorkerClaimMachine.updated s actor
  (SourceParallelWorkerClaimMachine.task birth next)runtime))observer
  (SourceParallelWorkerClaimMachine.put(SourceParallelWorkerClaimMachine.workers s)actor
   (SourceParallelWorkerClaimMachine.task birth next)observer)).
 destruct(Nat.eq_dec observer actor)as[Equal|Different].
 - subst observer;rewrite SourceParallelWorkerClaimMachine.put_same;exact Own.
 - rewrite SourceParallelWorkerClaimMachine.put_other by exact Different;
   eapply entry_frame;[apply Others;exact Different|apply Before].
Qed.
Lemma updated_same n s actor birth old next runtime:
 SourceParallelWorkerClaimMachine.workers s actor=Some(SourceParallelWorkerClaimMachine.task birth old)->
 Tracked n s->
 SourceParallelWorkerClaimMachine.cursor(SourceParallelWorkerClaimMachine.updated s actor
  (SourceParallelWorkerClaimMachine.task birth next)runtime)=SourceParallelWorkerClaimMachine.cursor s->
 (Matches n(SourceParallelWorkerClaimMachine.cursor s)actor old->Matches n(SourceParallelWorkerClaimMachine.cursor s)actor next)->
 Tracked n(SourceParallelWorkerClaimMachine.updated s actor(SourceParallelWorkerClaimMachine.task birth next)runtime).
Proof.
 intros At Before Cursor Convert;eapply updated;[exact Before| |].
 - rewrite Cursor;apply Convert;pose proof(Before actor)as Own;rewrite At in Own;exact Own.
 - intros observer Different;rewrite Cursor;apply frame_refl.
Qed.
Theorem queue_cursor V hash base gate ds jobs actor before after:
 SourcePromiseSelectedQueuePrimitives.Step V hash base gate ds jobs actor before after->
 SourceSchedulerQueueActorCursorEntry.cursor V after=SourceSchedulerQueueActorCursorEntry.cursor V before.
Proof.
 intro Run;destruct Run;try reflexivity.
 change(SourceSchedulerGlobalState.cursor V(SourceSchedulerQueueGlobalFrame.scheduler V
  (SourceSchedulerQueueActorState.select V actor s out))=
  SourceSchedulerGlobalState.cursor V(SourceSchedulerQueueGlobalFrame.scheduler V s)).
 rewrite(SourceSchedulerQueueGlobalFrame.selected V actor hash base gate ds jobs s out H);reflexivity.
Qed.
Theorem record_cursor ds hash base gate jobs key action before after:
 SourcePromiseConcreteRecordStep.run ds hash base gate jobs key action before=Some after->
 SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet after=
 SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet before.
Proof.
 intro Run;destruct(SourcePromiseConcreteRecordStep.decoded ds hash base gate jobs key action before after Run)
  as[cell[next[event[frames[At[Call[Activate Equal]]]]]]];subst after;reflexivity.
Qed.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs sharedId:nat)(noMark:bool).
Theorem step before actor after:
 SourceParallelWorkerClaimMachine.Step ds hash base gate jobs sharedId noMark before actor after->
 SourceParallelWorkerClaimAllocation.Future before->Tracked(length ds)before->Tracked(length ds)after.
Proof.
 intro Run;destruct Run as[s time At|s time lane handles At Inside|s time handles At|
 s actor birth timing key0 low high At|s actor birth timing low high At|
 s actor birth timing cont low high key0 At Missing|
 s actor birth timing cont low high key0 next At Free Physical|
 s actor birth timing cont low high key0 next At Pending Physical|
 s actor birth timing cont low high key0 cell answer At Pending Cell Reply|
 s actor birth timing cont low high key0 answer At|
 s actor birth timing low high raw At Invoke|
 s actor birth timing low high raw event At Tick|
 s actor birth timing low high answer At Reply|
 s actor birth timing low high previous At Returned Free|
 s actor birth timing low high next At Queue|
 s actor birth timing low high answer At Returned|
 s actor birth timing low high At Inside|
 s actor birth timing low high raw At Empty Invoke|
 s actor birth timing low high raw event At Tick|
 s actor birth timing low high key0 At Reply|
 s actor birth timing low high key0 local cell next At Inside Take Cell Request|
 s actor birth timing low high key0 At Outside Empty|
 s actor birth timing low high key0 cell next event At Cell Tick|
 s actor birth timing low high key0 cell next index answer At Cell Reply];intros Future Before.
 - exact Before.
 - assert(Empty:SourceParallelWorkerClaimMachine.workers s(S lane)=None).
   { unfold SourceParallelWorkerClaimAllocation.Future in Future;rewrite At in Future;apply Future;apply Nat.le_refl. }
   intro observer;change(Entry(length ds)(SourceParallelWorkerClaimMachine.cursor s)observer
    (SourceParallelWorkerClaimMachine.put(SourceParallelWorkerClaimMachine.workers s)(S lane)
     (SourceParallelWorkerClaimMachine.task
      (SourceParallelInstallTaskOrigins.origin lane SourceParallelInstallTaskOrigins.Dedicated
       (SourceParallelInstallTaskOrigins.worker sharedId noMark lane))
      (SourceParallelWorkerClaimMachine.Loop SourceStats.empty None 0 0))observer)).
   destruct(Nat.eq_dec observer(S lane))as[Equal|Different].
   + subst observer;rewrite SourceParallelWorkerClaimMachine.put_same;pose proof(Before(S lane))as Initial;rewrite Empty in Initial;exact Initial.
   + rewrite SourceParallelWorkerClaimMachine.put_other by exact Different;apply Before.
 - exact Before.
 - eapply(updated_same(length ds)s);[exact At|exact Before|reflexivity|exact(fun Own=>Own)].
 - eapply(updated_same(length ds)s);[exact At|exact Before|reflexivity|exact(fun Own=>Own)].
 - eapply(updated_same(length ds)s);[exact At|exact Before|reflexivity|exact(fun Own=>Own)].
 - eapply(updated_same(length ds)s);[exact At|exact Before| |exact(fun Own=>Own)].
   eapply record_cursor;exact Physical.
 - eapply(updated_same(length ds)s);[exact At|exact Before| |exact(fun Own=>Own)].
   eapply record_cursor;exact Physical.
 - eapply(updated_same(length ds)s);[exact At|exact Before|reflexivity|exact(fun Own=>Own)].
 - eapply(updated_same(length ds)s);[exact At|exact Before|reflexivity|].
   destruct answer;exact(fun Own=>Own).
 - eapply(updated_same(length ds)s);[exact At|exact Before|reflexivity|exact(fun Own=>Own)].
 - eapply(updated_same(length ds)s);[exact At|exact Before|reflexivity|exact(fun Own=>Own)].
 - eapply(updated_same(length ds)s);[exact At|exact Before|reflexivity|].
   destruct answer;exact(fun Own=>Own).
 - eapply(updated_same(length ds)s);[exact At|exact Before|reflexivity|exact(fun Own=>Own)].
 - eapply(updated_same(length ds)s);[exact At|exact Before| |exact(fun Own=>Own)].
   eapply queue_cursor;exact Queue.
 - eapply(updated_same(length ds)s);[exact At|exact Before|reflexivity|].
   destruct answer;exact(fun Own=>Own).
 - eapply(updated_same(length ds)s);[exact At|exact Before|reflexivity|].
   intro Own;split;[reflexivity|exact Own].
 - pose proof(Before actor)as Own;rewrite At in Own.
   eapply(updated(length ds)s);[exact Before| |].
   + eapply invoked;[exact Own|exact Invoke].
   + intros observer Different;eapply invoked_other;[exact Invoke|exact Different].
 - pose proof(Before actor)as Own;rewrite At in Own.
   eapply(updated(length ds)s);[exact Before| |].
   + eapply ticked;[exact Own|exact Tick].
   + intros observer Different;eapply ticked_other;[exact Tick|exact Different].
 - eapply(updated_same(length ds)s);[exact At|exact Before|reflexivity|].
   intro Own;split;[reflexivity|eapply replied;[exact Own|exact Reply]].
 - pose proof(Before actor)as Own;rewrite At in Own;destruct Own as[Key Blocks].
   destruct(consumed(SourceParallelWorkerClaimMachine.cursor s)actor local key0 low high Blocks Take)
    as[Read[Block Other]].
   eapply(updated(length ds)s);[exact Before|exact Block|exact Other].
 - pose proof(Before actor)as Own;rewrite At in Own;destruct Own as[Key Blocks].
   destruct(skipped(SourceParallelWorkerClaimMachine.cursor s)actor low high Blocks)as[Block Other].
   eapply(updated(length ds)s);[exact Before|exact Block|exact Other].
 - eapply(updated_same(length ds)s);[exact At|exact Before|reflexivity|exact(fun Own=>Own)].
 - eapply(updated_same(length ds)s);[exact At|exact Before|reflexivity|].
   destruct answer;exact(fun Own=>Own).
Qed.
Theorem reachable stride programs actors after:
 SourceParallelWorkerClaimMachine.Runs ds hash base gate jobs sharedId noMark
  (SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs)actors after->
 Tracked(length ds)after.
Proof.
 intro Run.
 assert(Initial:SourceParallelWorkerClaimAllocation.Future(SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs) /\
  Tracked(length ds)(SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs))
  by(split;[intro;reflexivity|apply initial]).
 revert Initial;induction Run as[s|s actor mid actors after First Rest IH];intros[Future Before];[exact Before|].
 apply IH;split.
 - eapply SourceParallelWorkerClaimAllocation.future_step;[exact First|exact Future].
 - eapply step;[exact First|exact Future|exact Before].
Qed.
Theorem selected_bounds stride programs actors s actor birth timing low high key:
 SourceParallelWorkerClaimMachine.Runs ds hash base gate jobs sharedId noMark
  (SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs)actors s->
 SourceParallelWorkerClaimMachine.workers s actor=Some(SourceParallelWorkerClaimMachine.task birth
  (SourceParallelWorkerClaimMachine.CursorSelected timing low high key))->
 low=key /\ SourceSchedulerLocalCursor.blocks(SourceParallelWorkerClaimMachine.cursor s)actor=(low,high).
Proof.
 intros History At;pose proof(reachable stride programs actors s History actor)as Bound;rewrite At in Bound;exact Bound.
Qed.
End Program.
(** This is a drafted preservation proof, not a checked endpoint. It
    supplies ghost/outer-bound alignment without an extra runtime guard.
    Counter-call availability and saturated condition-wait progression,
    native allocation/identity, installation and full Main still remain. *)
End SourceParallelWorkerCursorAlignment.
