(** Uncompiled draft. A worker may have one outstanding dependency-count
    call, at its stored CountWaiting key. Every other counter reference is
    available to that actor. Foreign callers preserve its actual phase;
    delivery supplies the selected actor's returned physical value. *)
From Stdlib Require Import Lists.List.
From Stdlib Require Import Arith.PeanoNat.
From Stdlib Require Import micromega.Lia.
From ConLeche Require Import Syntax.
From ConLeche Require Import SourceStats.
From ConLeche Require Import SourceDeferredBase.
From ConLeche Require Import SourceParallelWorkerClaimMachine.
From ConLeche Require Import SourceParallelWorkerClaimAllocation.
From ConLeche Require Import SourceParallelWorkerCursorAlignment.
From ConLeche Require Import SourceParallelInstallTaskOrigins.
From ConLeche Require Import SourceParallelInstallSpawnPrefix.
From ConLeche Require Import SourceParallelWorkerInitial.
From ConLeche Require Import SourceParallelInstallBody.
From ConLeche Require Import SourcePromiseCallerPhysical.
From ConLeche Require Import SourcePromiseSelectedQueuePrimitives.
From ConLeche Require Import SourcePromiseSelectedCursorPrimitives.
From ConLeche Require Import SourcePromiseConcreteRecordStep.
From ConLeche Require Import SourceSchedulerCounterCells.
From ConLeche Require Import SourceSchedulerCounterCellSteps.
From ConLeche Require Import SourceSchedulerCounterArrayCalls.
From ConLeche Require Import SourceSchedulerCounterTickProgress.
From ConLeche Require Import SourceSchedulerLabelledRef.
From ConLeche Require Import SourceSchedulerQueueActorReleaseEntry.
From ConLeche Require Import SourceSchedulerQueueActorCursorEntry.
From ConLeche Require Import SourceSchedulerQueueActorCounterTicks.
From ConLeche Require Import SourceSchedulerQueueActorAmbientExecution.
From ConLeche Require Import SourceSchedulerQueueActorState.
From ConLeche Require Import SourceSchedulerQueueGlobalFrame.
From ConLeche Require Import SourceSchedulerGlobalState.
From ConLeche Require Import SourceSchedulerGlobalReady.
From ConLeche Require Import SourceSchedulerLocalCursor.
From ConLeche Require Import SourceSchedulerBlockOwnership.
From ConLeche Require Import SourceSchedulerCursorRecordTicks.
From ConLeche Require Import SourceSchedulerCursorBranches.
From ConLeche Require Import SourceSchedulerCursorCalls.
From ConLeche Require Import SourceTypedRefProtocol.
From ConLeche Require Import SourceTypedRefHistory.
From ConLeche Require Import SourceTypedRefThreadFrames.
From ConLeche Require Import ExportRoundsSet.
Unset Implicit Arguments.
Module SourceParallelWorkerCounterAvailability.
Definition expected pc:=match pc with
 |SourceParallelWorkerClaimMachine.CountWaiting _ _ _ key=>Some key|_=>None end.
Definition busy(table:nat->option SourceParallelWorkerClaimMachine.Task)(actor:nat):=match table actor with
 |None=>None|Some task=>expected(SourceParallelWorkerClaimMachine.workerPC task)end.
Definition Quiet cells table:=forall actor key cell,nth_error cells key=Some cell->
 busy table actor<>Some key->SourceSchedulerQueueActorReleaseEntry.Available actor cell.
Definition Tracked s:=Quiet(SourceParallelWorkerClaimMachine.counts s)(SourceParallelWorkerClaimMachine.workers s).
Lemma available_frame actor before after:
 SourceTypedRefProtocol.threads(SourceSchedulerCounterTickProgress.reference after)actor=
 SourceTypedRefProtocol.threads(SourceSchedulerCounterTickProgress.reference before)actor->
 SourceSchedulerQueueActorReleaseEntry.Available actor before->SourceSchedulerQueueActorReleaseEntry.Available actor after.
Proof. intro Same;unfold SourceSchedulerQueueActorReleaseEntry.Available;rewrite Same;exact(fun Before=>Before). Qed.
Lemma request_other actor token cell after observer:
 SourceSchedulerCounterCells.Valid cell->SourceSchedulerCounterCells.request actor token cell=Some after->observer<>actor->
 SourceTypedRefProtocol.threads(SourceSchedulerCounterTickProgress.reference after)observer=
 SourceTypedRefProtocol.threads(SourceSchedulerCounterTickProgress.reference cell)observer.
Proof.
 intros Valid Run Different.
 pose proof(proj1(proj2(SourceSchedulerCounterCellSteps.request actor token cell after Valid Run)))as Call.
 unfold SourceSchedulerLabelledRef.invoke in Call.
 destruct(SourceTypedRefHistory.invoke nat nat actor(SourceSchedulerLabelledRef.request token)
  (SourceSchedulerLabelledRef.reference(SourceSchedulerCounterCells.counter cell)))as[raw|]eqn:Invoke;[|discriminate].
 injection Call as Equal;unfold SourceSchedulerCounterTickProgress.reference;rewrite<-Equal;
 cbn[SourceSchedulerLabelledRef.reference SourceSchedulerLabelledRef.called].
 eapply SourceTypedRefThreadFrames.invoke_other;[exact Invoke|exact Different].
Qed.
Lemma tick_other actor cell after event observer:
 SourceSchedulerCounterCells.Valid cell->SourceSchedulerCounterCells.advance actor cell=Some(after,event)->observer<>actor->
 SourceTypedRefProtocol.threads(SourceSchedulerCounterTickProgress.reference after)observer=
 SourceTypedRefProtocol.threads(SourceSchedulerCounterTickProgress.reference cell)observer.
Proof.
 intros Valid Run Different.
 pose proof(proj1(proj2(SourceSchedulerCounterCellSteps.advance actor cell after event Valid Run)))as Call.
 unfold SourceSchedulerLabelledRef.advance in Call.
 destruct(SourceTypedRefProtocol.tick actor(SourceSchedulerLabelledRef.reference(SourceSchedulerCounterCells.counter cell)))
  as[[raw ev]|]eqn:Tick;[|discriminate].
 injection Call as Equal Event;subst ev;unfold SourceSchedulerCounterTickProgress.reference;rewrite<-Equal.
 assert(Ref:SourceSchedulerLabelledRef.reference(match event with
   |SourceTypedRefProtocol.Modify who _ _ _=>SourceSchedulerLabelledRef.released(SourceSchedulerCounterCells.counter cell)raw who
   |_=>SourceSchedulerLabelledRef.unchanged(SourceSchedulerCounterCells.counter cell)raw end)=raw)
  by(destruct event;reflexivity).
 rewrite Ref;eapply SourceTypedRefThreadFrames.tick_other;[exact Tick|exact Different].
Qed.
Lemma delivered actor cell after index answer:
 SourceSchedulerCounterCells.Valid cell->SourceSchedulerCounterCells.deliver actor cell=Some(after,(index,answer))->
 SourceSchedulerCounterTickProgress.reference after=SourceSchedulerCounterTickProgress.reference cell /\
 SourceSchedulerQueueActorReleaseEntry.Available actor after.
Proof.
 intros Valid Run;pose proof(proj1(proj2(SourceSchedulerCounterCells.delivered actor cell after index answer Valid Run)))as Same.
 assert(Reference:SourceSchedulerCounterTickProgress.reference after=SourceSchedulerCounterTickProgress.reference cell)
  by(unfold SourceSchedulerCounterTickProgress.reference;rewrite Same;reflexivity).
 split;[exact Reference|].
 destruct(SourcePromiseSelectedCursorPrimitives.delivered_value actor cell after index answer(proj1 Valid)Run)as[value[Returned Answer]].
 right;exists(inr value);rewrite Reference;exact Returned.
Qed.
Lemma busy_same table actor value:
 busy(SourceParallelWorkerClaimMachine.put table actor value)actor=expected(SourceParallelWorkerClaimMachine.workerPC value).
Proof. unfold busy;rewrite SourceParallelWorkerClaimMachine.put_same;reflexivity. Qed.
Lemma busy_other table actor value observer:observer<>actor->
 busy(SourceParallelWorkerClaimMachine.put table actor value)observer=busy table observer.
Proof. intro Different;unfold busy;rewrite SourceParallelWorkerClaimMachine.put_other by exact Different;reflexivity. Qed.
Lemma updated_same s actor old value runtime:
 SourceParallelWorkerClaimMachine.workers s actor=old->Tracked s->
 (match old with None=>None|Some task=>expected(SourceParallelWorkerClaimMachine.workerPC task)end)=expected(SourceParallelWorkerClaimMachine.workerPC value)->
 SourceParallelWorkerClaimMachine.counts(SourceParallelWorkerClaimMachine.updated s actor value runtime)=SourceParallelWorkerClaimMachine.counts s->
 Tracked(SourceParallelWorkerClaimMachine.updated s actor value runtime).
Proof.
 intros At Before Kind Counts observer key cell Cell Need;rewrite Counts in Cell.
 change(busy(SourceParallelWorkerClaimMachine.put(SourceParallelWorkerClaimMachine.workers s)actor value)observer<>Some key)in Need.
 apply(Before observer key cell Cell);destruct(Nat.eq_dec observer actor)as[Equal|Different].
 - subst observer;rewrite busy_same in Need;unfold busy;rewrite At,Kind;exact Need.
 - rewrite busy_other in Need by exact Different;exact Need.
Qed.
Lemma changed cells table actor birth old next key cell after:
 Quiet cells table->table actor=Some(SourceParallelWorkerClaimMachine.task birth old)->nth_error cells key=Some cell->
 (forall index,index<>key->expected next<>Some index->expected old<>Some index)->
 (forall observer,busy(SourceParallelWorkerClaimMachine.put table actor(SourceParallelWorkerClaimMachine.task birth next))observer<>Some key->
  SourceSchedulerQueueActorReleaseEntry.Available observer after)->
 Quiet(ExportRoundsSet.set SourceSchedulerCounterCells.Cell cells key after)
  (SourceParallelWorkerClaimMachine.put table actor(SourceParallelWorkerClaimMachine.task birth next)).
Proof.
 intros Before At Cell Away Target observer index value Lookup Need.
 destruct(Nat.eq_dec index key)as[Equal|Different].
 - subst index;rewrite(SourceSchedulerCounterArrayCalls.same cells key cell after Cell)in Lookup;
   injection Lookup as Equal;subst value;apply Target;exact Need.
 - rewrite SourceSchedulerCounterArrayCalls.other in Lookup by exact Different.
   apply(Before observer index value Lookup);destruct(Nat.eq_dec observer actor)as[Equal|Other].
   + subst observer;rewrite busy_same in Need;unfold busy;rewrite At;apply Away;[exact Different|exact Need].
   + rewrite busy_other in Need by exact Other;exact Need.
Qed.
Theorem queue_counts V hash base gate ds jobs actor before after:
 SourcePromiseSelectedQueuePrimitives.Step V hash base gate ds jobs actor before after->
 SourceSchedulerGlobalState.counts V(SourceSchedulerQueueActorCounterTicks.scheduler V after)=
 SourceSchedulerGlobalState.counts V(SourceSchedulerQueueActorCounterTicks.scheduler V before).
Proof.
 intro Run;destruct Run;try reflexivity.
 change(SourceSchedulerGlobalState.counts V(SourceSchedulerQueueGlobalFrame.scheduler V
  (SourceSchedulerQueueActorState.select V actor s out))=
  SourceSchedulerGlobalState.counts V(SourceSchedulerQueueGlobalFrame.scheduler V s)).
 rewrite(SourceSchedulerQueueGlobalFrame.selected V actor hash base gate ds jobs s out H);reflexivity.
Qed.
Theorem record_counts ds hash base gate jobs key action before after:
 SourcePromiseConcreteRecordStep.run ds hash base gate jobs key action before=Some after->
 SourceSchedulerGlobalState.counts SourceParallelInstallBody.Packet(SourceSchedulerQueueActorCounterTicks.scheduler SourceParallelInstallBody.Packet after)=
 SourceSchedulerGlobalState.counts SourceParallelInstallBody.Packet(SourceSchedulerQueueActorCounterTicks.scheduler SourceParallelInstallBody.Packet before).
Proof.
 intro Run;destruct(SourcePromiseConcreteRecordStep.decoded ds hash base gate jobs key action before after Run)
  as[cell[next[event[frames[At[Call[Activate Equal]]]]]]];subst after;reflexivity.
Qed.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs sharedId:nat)(noMark:bool).
Definition Range pc:=match pc with
 |SourceParallelWorkerClaimMachine.CursorSelected _ low high key=>key<length ds->low<high
 |_=>True end.
Definition Ranged s:=forall actor value,SourceParallelWorkerClaimMachine.workers s actor=Some value->
 Range(SourceParallelWorkerClaimMachine.workerPC value).
Lemma updated_range s actor value runtime:Ranged s->Range(SourceParallelWorkerClaimMachine.workerPC value)->
 Ranged(SourceParallelWorkerClaimMachine.updated s actor value runtime).
Proof.
 intros Before Own observer task At;change(SourceParallelWorkerClaimMachine.put(SourceParallelWorkerClaimMachine.workers s)actor value observer=Some task)in At.
 destruct(Nat.eq_dec observer actor)as[Equal|Different].
 - subst observer;rewrite SourceParallelWorkerClaimMachine.put_same in At;injection At as Equal;subst task;exact Own.
 - rewrite SourceParallelWorkerClaimMachine.put_other in At by exact Different;exact(Before observer task At).
Qed.
Theorem range_step before actor after:
 SourceParallelWorkerClaimMachine.Step ds hash base gate jobs sharedId noMark before actor after->Ranged before->Ranged after.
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
 s actor birth timing low high key0 cell next index answer At Cell Reply];intro Before.
 - exact Before.
 - eapply(updated_range s _ _ (SourceParallelWorkerClaimMachine.common s));[exact Before|exact I].
 - exact Before.
 - eapply(updated_range s _ _ (SourceParallelWorkerClaimMachine.common s));[exact Before|exact I].
 - eapply(updated_range s _ _ (SourceParallelWorkerClaimMachine.common s));[exact Before|exact I].
 - eapply(updated_range s _ _ (SourceParallelWorkerClaimMachine.common s));[exact Before|exact I].
 - eapply(updated_range s _ _ (SourceParallelWorkerClaimMachine.common s));[exact Before|exact I].
 - eapply(updated_range s _ _ (SourceParallelWorkerClaimMachine.common s));[exact Before|exact I].
 - eapply(updated_range s _ _ (SourceParallelWorkerClaimMachine.common s));[exact Before|exact I].
 - eapply(updated_range s _ _ (SourceParallelWorkerClaimMachine.common s));[exact Before|destruct answer;exact I].
 - eapply(updated_range s _ _ (SourceParallelWorkerClaimMachine.common s));[exact Before|exact I].
 - eapply(updated_range s _ _ (SourceParallelWorkerClaimMachine.common s));[exact Before|exact I].
 - eapply(updated_range s _ _ (SourceParallelWorkerClaimMachine.common s));[exact Before|destruct answer;exact I].
 - eapply(updated_range s _ _ (SourceParallelWorkerClaimMachine.common s));[exact Before|exact I].
 - eapply(updated_range s _ _ (SourceParallelWorkerClaimMachine.common s));[exact Before|exact I].
 - eapply(updated_range s _ _ (SourceParallelWorkerClaimMachine.common s));[exact Before|destruct answer;exact I].
 - eapply(updated_range s _ _ (SourceParallelWorkerClaimMachine.common s));[exact Before|intro Bound;exact Inside].
 - eapply(updated_range s _ _ (SourceParallelWorkerClaimMachine.common s));[exact Before|exact I].
 - eapply(updated_range s _ _ (SourceParallelWorkerClaimMachine.common s));[exact Before|exact I].
 - eapply(updated_range s _ _ (SourceParallelWorkerClaimMachine.common s));[exact Before|exact(SourceSchedulerCursorCalls.advances(length ds)key0)].
 - eapply(updated_range s _ _ (SourceParallelWorkerClaimMachine.common s));[exact Before|exact I].
 - eapply(updated_range s _ _ (SourceParallelWorkerClaimMachine.common s));[exact Before|exact I].
 - eapply(updated_range s _ _ (SourceParallelWorkerClaimMachine.common s));[exact Before|exact I].
 - eapply(updated_range s _ _ (SourceParallelWorkerClaimMachine.common s));[exact Before|destruct answer;exact I].
Qed.
Theorem range_reachable stride programs actors after:
 SourceParallelWorkerClaimMachine.Runs ds hash base gate jobs sharedId noMark
  (SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs)actors after->Ranged after.
Proof.
 intro Run;assert(Initial:Ranged(SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs))
  by(intros actor value At;discriminate).
 revert Initial;induction Run as[s|s actor mid actors after First Rest IH];intro Before;[exact Before|].
 apply IH;eapply range_step;[exact First|exact Before].
Qed.
Theorem step before actor after:
 SourceParallelWorkerClaimMachine.Step ds hash base gate jobs sharedId noMark before actor after->
 SourceParallelWorkerClaimAllocation.Future before->SourceSchedulerCounterArrayCalls.Valid(SourceParallelWorkerClaimMachine.counts before)->
 Tracked before->Tracked after.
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
 s actor birth timing low high key0 cell next index answer At Cell Reply];intros Future Cells Before.
 - exact Before.
 - assert(Empty:SourceParallelWorkerClaimMachine.workers s(S lane)=None).
   { unfold SourceParallelWorkerClaimAllocation.Future in Future;rewrite At in Future;apply Future;apply Nat.le_refl. }
   eapply(updated_same s);[exact Empty|exact Before|reflexivity|reflexivity].
 - exact Before.
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|eapply record_counts;exact Physical].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|eapply record_counts;exact Physical].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before| |reflexivity];destruct answer;reflexivity.
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before| |reflexivity];destruct answer;reflexivity.
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|eapply queue_counts;exact Queue].
 - eapply(updated_same s);[exact At|exact Before| |reflexivity];destruct answer;reflexivity.
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(changed(SourceParallelWorkerClaimMachine.counts s)(SourceParallelWorkerClaimMachine.workers s));[exact Before|exact At|exact Cell| |].
   + intros index Different Need;discriminate.
   + intros observer Need;assert(Different:observer<>actor).
     { intro Equal;subst observer;rewrite busy_same in Need;apply Need;reflexivity. }
     eapply available_frame;[eapply request_other;[eapply SourceSchedulerCounterArrayCalls.member;[exact Cells|exact Cell]|exact Request|exact Different]|].
     apply(Before observer key0 cell Cell);rewrite busy_other in Need by exact Different;exact Need.
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(changed(SourceParallelWorkerClaimMachine.counts s)(SourceParallelWorkerClaimMachine.workers s));[exact Before|exact At|exact Cell| |].
   + intros index Different Need;exact Need.
   + intros observer Need;assert(Different:observer<>actor).
     { intro Equal;subst observer;rewrite busy_same in Need;apply Need;reflexivity. }
     eapply available_frame;[eapply tick_other;[eapply SourceSchedulerCounterArrayCalls.member;[exact Cells|exact Cell]|exact Tick|exact Different]|].
     apply(Before observer key0 cell Cell);rewrite busy_other in Need by exact Different;exact Need.
 - pose proof(SourceSchedulerCounterArrayCalls.member(SourceParallelWorkerClaimMachine.counts s)key0 cell Cells Cell)as Valid.
   destruct(delivered actor cell next index answer Valid Reply)as[Reference Available].
   eapply(changed(SourceParallelWorkerClaimMachine.counts s)(SourceParallelWorkerClaimMachine.workers s));[exact Before|exact At|exact Cell| |].
   + intros other Different Need;intro Equal;injection Equal as Same;apply Different;symmetry;exact Same.
   + intros observer Need;destruct(Nat.eq_dec observer actor)as[Equal|Different].
     * subst observer;exact Available.
     * eapply available_frame;[rewrite Reference;reflexivity|].
       apply(Before observer key0 cell Cell);rewrite busy_other in Need by exact Different;exact Need.
Qed.
Theorem initial stride programs:Tracked(SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs).
Proof.
 intros actor key cell Cell Need.
 change(nth_error(SourceSchedulerCounterArrayCalls.initial(SourceSchedulerGlobalReady.values hash base gate ds))key=Some cell)in Cell.
 unfold SourceSchedulerCounterArrayCalls.initial in Cell;rewrite nth_error_map in Cell.
 destruct(nth_error(SourceSchedulerGlobalReady.values hash base gate ds)key)as[value|]eqn:At;[|discriminate].
 injection Cell as Equal;subst cell;left;reflexivity.
Qed.
Section Semantics.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)(parts:nat).
Definition Physical s:=SourceSchedulerQueueActorAmbientExecution.Valid SourceParallelInstallBody.Packet hash base gate ds jobs
 (SourceParallelWorkerClaimMachine.scheduler s).
Lemma physical_step before actor after:
 SourceParallelWorkerClaimMachine.Step ds hash base gate jobs sharedId noMark before actor after->Physical before->Physical after.
Proof.
 intros Run Before;destruct(SourceParallelWorkerClaimMachine.caller_projection mode fuel pins ds hash parts base gate jobs sharedId noMark
  before actor after Run)as[Same|Actual].
 - unfold Physical,SourceParallelWorkerClaimMachine.scheduler;rewrite Same;exact Before.
 - exact(SourcePromiseCallerPhysical.step mode fuel pins ds hash parts base gate jobs _ _ Actual Before).
Qed.
Lemma cells s:Physical s->SourceSchedulerCounterArrayCalls.Valid(SourceParallelWorkerClaimMachine.counts s).
Proof.
 intro Valid;pose proof(SourceSchedulerQueueActorCursorEntry.global SourceParallelInstallBody.Packet hash base gate ds jobs
  (SourceParallelWorkerClaimMachine.scheduler s)(proj1 Valid))as Global;exact(proj1(proj2(proj2 Global))).
Qed.
Theorem reachable stride programs actors after:
 SourceParallelWorkerClaimMachine.Runs ds hash base gate jobs sharedId noMark
  (SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs)actors after->Tracked after.
Proof.
 intro Run.
 assert(Initial:SourceParallelWorkerClaimAllocation.Future(SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs) /\
  Physical(SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs) /\
  Tracked(SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs)).
 { split;[intro;reflexivity|split;[exact(proj1(SourceParallelWorkerInitial.resources ds hash base gate jobs 0))|apply initial]]. }
 revert Initial;induction Run as[s|s actor mid actors after First Rest IH];intros[Future[PhysicalBefore Before]];[exact Before|].
 apply IH;split.
 - eapply SourceParallelWorkerClaimAllocation.future_step;[exact First|exact Future].
 - split;[eapply physical_step;[exact First|exact PhysicalBefore]|eapply step;[exact First|exact Future|apply cells;exact PhysicalBefore|exact Before]].
Qed.
Theorem selected_ready stride programs actors s actor birth timing low high key:
 SourceParallelWorkerClaimMachine.Runs ds hash base gate jobs sharedId noMark
  (SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs)actors s->
 SourceParallelWorkerClaimMachine.workers s actor=Some(SourceParallelWorkerClaimMachine.task birth
  (SourceParallelWorkerClaimMachine.CursorSelected timing low high key))->
 SourceSchedulerQueueActorReleaseEntry.Ready SourceParallelInstallBody.Packet actor(SourceParallelWorkerClaimMachine.scheduler s).
Proof.
 intros History At index cell Cell;apply(reachable stride programs actors s History actor index cell Cell).
 unfold busy;rewrite At;discriminate.
Qed.
Theorem selected_request stride programs actors s actor birth timing low high key:
 SourceParallelWorkerClaimMachine.Runs ds hash base gate jobs sharedId noMark
  (SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs)actors s->
 SourceParallelWorkerClaimMachine.workers s actor=Some(SourceParallelWorkerClaimMachine.task birth
  (SourceParallelWorkerClaimMachine.CursorSelected timing low high key))->key<length ds->
 exists after,SourceParallelWorkerClaimMachine.Step ds hash base gate jobs sharedId noMark s actor after /\
 SourceParallelWorkerClaimMachine.workers after actor=Some(SourceParallelWorkerClaimMachine.task birth
  (SourceParallelWorkerClaimMachine.CountWaiting timing(S low)high key)).
Proof.
 intros History At Inside.
 pose proof(range_reachable stride programs actors s History actor _ At Inside)as Nonempty.
 destruct(SourceParallelWorkerCursorAlignment.selected_bounds ds hash base gate jobs sharedId noMark
  stride programs actors s actor birth timing low high key History At)as[Key Blocks].
 destruct(SourceSchedulerCursorBranches.local actor(SourceParallelWorkerClaimMachine.cursor s)low high Blocks Nonempty)
  as[local[Take Rest]].
 assert(ActualTake:SourceSchedulerLocalCursor.consume actor(SourceParallelWorkerClaimMachine.cursor s)=Some(local,key))by(rewrite<-Key;exact Take).
 pose proof(SourceParallelWorkerClaimMachine.caller_history mode fuel pins ds hash parts base gate jobs sharedId noMark _ _ _ History)as Callers.
 pose proof(SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base gate jobs _ Callers)as PhysicalNow.
 pose proof(SourceSchedulerQueueActorCursorEntry.global SourceParallelInstallBody.Packet hash base gate ds jobs
  (SourceParallelWorkerClaimMachine.scheduler s)(proj1 PhysicalNow))as Global.
 destruct(proj2(proj2 Global))as[Cells Size].
 change(length(SourceParallelWorkerClaimMachine.counts s)=length ds)in Size.
 assert(Bound:key<length(SourceParallelWorkerClaimMachine.counts s))by(rewrite Size;exact Inside).
 destruct(nth_error(SourceParallelWorkerClaimMachine.counts s)key)as[cell|]eqn:Cell.
 2:{apply nth_error_Some in Bound;rewrite Cell in Bound;contradiction. }
 pose proof(SourceSchedulerCounterArrayCalls.member _ key cell Cells Cell)as Valid.
 destruct(SourceSchedulerQueueActorReleaseEntry.request actor key cell Valid
  (selected_ready stride programs actors s actor birth timing low high key History At key cell Cell))as[next[Request Waiting]].
 exists(SourceParallelWorkerClaimMachine.updated s actor(SourceParallelWorkerClaimMachine.task birth
  (SourceParallelWorkerClaimMachine.CountWaiting timing(S low)high key))
  (SourceParallelWorkerClaimMachine.queued s(SourcePromiseSelectedCursorPrimitives.taken SourceParallelInstallBody.Packet
   (SourceParallelWorkerClaimMachine.scheduler s)local key next))).
 split;[eapply SourceParallelWorkerClaimMachine.cursor_take;[exact At|exact Inside|exact ActualTake|exact Cell|exact Request]|apply SourceParallelWorkerClaimMachine.put_same].
Qed.
Theorem selected_saturated stride programs actors s actor birth timing low high key:
 SourceParallelWorkerClaimMachine.Runs ds hash base gate jobs sharedId noMark
  (SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs)actors s->
 SourceParallelWorkerClaimMachine.workers s actor=Some(SourceParallelWorkerClaimMachine.task birth
  (SourceParallelWorkerClaimMachine.CursorSelected timing low high key))->length ds<=key->
 exists after,SourceParallelWorkerClaimMachine.Step ds hash base gate jobs sharedId noMark s actor after /\
 SourceParallelWorkerClaimMachine.workers after actor=Some(SourceParallelWorkerClaimMachine.task birth
  (SourceParallelWorkerClaimMachine.WaitBoundary timing(S low)high)).
Proof.
 intros History At Outside.
 destruct(SourceParallelWorkerCursorAlignment.selected_bounds ds hash base gate jobs sharedId noMark
  stride programs actors s actor birth timing low high key History At)as[Key Blocks].
 pose proof(SourceParallelWorkerClaimMachine.caller_history mode fuel pins ds hash parts base gate jobs sharedId noMark _ _ _ History)as Callers.
 pose proof(SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base gate jobs _ Callers)as PhysicalNow.
 pose proof(SourceSchedulerQueueActorCursorEntry.global SourceParallelInstallBody.Packet hash base gate ds jobs
  (SourceParallelWorkerClaimMachine.scheduler s)(proj1 PhysicalNow))as Global.
 destruct(proj1(proj2 Global))as[frontier[Good[Safe[Bound[Unique[Used Owned]]]]]].
 assert(Empty:high<=low).
 { destruct(Nat.le_gt_cases high low)as[Empty|Nonempty];[exact Empty|].
   assert(Inside:SourceSchedulerBlockOwnership.inside(SourceSchedulerLocalCursor.blocks(SourceParallelWorkerClaimMachine.cursor s)actor)low)
    by(rewrite Blocks;change(low<=low /\ low<high);split;[apply Nat.le_refl|exact Nonempty]).
   pose proof(proj1(Owned actor low Inside));lia. }
 exists(SourceParallelWorkerClaimMachine.updated s actor(SourceParallelWorkerClaimMachine.task birth
  (SourceParallelWorkerClaimMachine.WaitBoundary timing(S low)high))
  (SourceParallelWorkerClaimMachine.queued s(SourceSchedulerCursorRecordTicks.move SourceParallelInstallBody.Packet
   (SourceParallelWorkerClaimMachine.scheduler s)(SourceSchedulerLocalCursor.skip actor(SourceParallelWorkerClaimMachine.cursor s))))).
 split.
 - eapply SourceParallelWorkerClaimMachine.cursor_saturated;[exact At|exact Outside|rewrite Blocks;exact Empty].
 - apply SourceParallelWorkerClaimMachine.put_same.
Qed.
End Semantics.
End Program.
End SourceParallelWorkerCounterAvailability.
