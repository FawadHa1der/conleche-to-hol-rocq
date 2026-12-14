(** ParInstall.lean 696-699.  The Next branch uses the actual common
    runtime and main actor zero.  A logical true stop does not imply a
    physically full stop cell.  Before a true branch we can schedule the
    Get holder for at most two real worker ticks to meet the existing
    cleanup trace guard.  This is one finite schedule, not a source wait.
    The false branch needs no such ticks and changes nothing.

    The initialized slice here ends claims at InstallBoundary and does
    not yet model worker publication or reachability from commit/catch.
    Its array is still the initial one.  For future publishing prefixes
    we separately prove what any completed cleanup preserves and reads. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase
 SourceParallelWorkerStopSuffix SourceParallelWorkerStopSuffixInvariant
 SourceParallelWorkerStopNoMiss SourceParallelWorkerRefinedFoundation
 SourceParallelWorkerClaimMachine SourceParallelRefinedMainQueueInvariant
 SourceParallelRefinedStopInvariant SourceSchedulerMutex SourceTypedRefProtocol
 SourceTypedRefGetCall SourceTypedRefAwait SourceParallelRuntimeCleanupState
 SourceParallelRuntimeCleanupTrace SourceParallelRuntimeCleanupWalk
 SourceDeferredPromiseLookup SourcePromiseProtocol SourcePromiseSlots
 SourcePromiseAtomic SourcePromiseArrayHistory SourcePromiseConcurrentCleanup
 SourcePromiseCleanupObserved.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerStopCleanup.
Module SS:=SourceParallelWorkerStopSuffix.
Module SI:=SourceParallelWorkerStopSuffixInvariant.
Module NM:=SourceParallelWorkerStopNoMiss.
Module R:=SourceParallelWorkerRefinedFoundation.
Module W:=SourceParallelWorkerClaimMachine.
Module MQ:=SourceParallelRefinedMainQueueInvariant.
Module S:=SourceParallelRefinedStopInvariant.
Module M:=SourceSchedulerMutex.
Module P:=SourceTypedRefProtocol.
Module G:=SourceTypedRefGetCall.
Module CS:=SourceParallelRuntimeCleanupState.
Module CT:=SourceParallelRuntimeCleanupTrace.
Module CW:=SourceParallelRuntimeCleanupWalk.
Module D:=SourceDeferredPromiseLookup.
Module Q:=SourcePromiseProtocol.
Module A:=SourcePromiseAtomic.
Module AH:=SourcePromiseArrayHistory.
Module CC:=SourcePromiseConcurrentCleanup.

(** There is no pending modify in the stop protocol at Next. *)
Lemma pending pc : S.pending pc=true -> R.StopPending pc.
Proof.
 destruct pc as [pc|timing low high pc]; destruct pc;
 cbn [S.pending R.StopPending]; intro H; try discriminate; exact I.
Qed.

Lemma holder s actor :
 S.Invariant (SS.view s) -> SS.tasks s 0=None ->
 P.owned (P.threads (SS.ref s) actor)=Some true ->
 exists t copied, actor<>0 /\ SS.tasks s actor=Some t /\
 R.StopPending (R.taskPC t) /\ P.threads (SS.ref s) actor=P.HeldGet true copied.
Proof.
 intros Invariant Absent Own.
 assert (Busy:S.busy (SS.tasks s) actor=true).
 { pose proof (Invariant actor) as Fit.
   change (S.Required (S.busy (SS.tasks s) actor) (SS.ref s) actor) in Fit.
   destruct (S.busy (SS.tasks s) actor); [reflexivity|].
   change (G.Available bool unit actor (SS.ref s)) in Fit.
   destruct Fit as [Idle|[answer Reply]]; [rewrite Idle in Own|rewrite Reply in Own]; discriminate. }
 pose proof (Invariant actor) as Fit.
 change (S.Required (S.busy (SS.tasks s) actor) (SS.ref s) actor) in Fit.
 rewrite Busy in Fit. change (S.Fits (SS.ref s) actor) in Fit.
 unfold S.busy in Busy. destruct (SS.tasks s actor) as [t|] eqn:At; [|discriminate].
 assert (Different:actor<>0) by (intro Equal; subst actor; congruence).
 unfold S.Fits in Fit.
 destruct (P.threads (SS.ref s) actor) as [| |f|value copied|f value|reply|next];
   cbn [P.owned] in Own; try discriminate.
 - injection Own as Equal. subst value. exists t,copied.
   split; [exact Different|split; [reflexivity|split; [apply pending;exact Busy|reflexivity]]].
 - exact (False_rect _ Fit).
Qed.

Definition copied s actor:=SS.stopped s
 (P.update (SS.ref s) actor (P.HeldGet true true)) (SS.pc s).
Definition released s actor:=SS.stopped s
 (P.mkState (Some true) (P.replace (P.threads (SS.ref s)) actor (P.Returned (inl true)))) (SS.pc s).

Lemma release s actor t :
 actor<>0 -> SS.tasks s actor=Some t -> R.StopPending (R.taskPC t) ->
 P.threads (SS.ref s) actor=P.HeldGet true true ->
 SS.Step s actor (released s actor).
Proof.
 intros Different At Pending Held. unfold released, SS.stopped.
 apply SS.worker; [exact Different|].
 eapply R.stop_tick with (t:=t) (event:=@P.Read bool unit actor true);
   [exact At|exact Pending| |].
 - change (S.Fits (SS.ref s) actor). unfold S.Fits. rewrite Held. exact I.
 - unfold SS.ref in Held. unfold P.tick. rewrite Held. reflexivity.
Qed.

Lemma duplicate s actor t :
 actor<>0 -> SS.tasks s actor=Some t -> R.StopPending (R.taskPC t) ->
 P.threads (SS.ref s) actor=P.HeldGet true false ->
 SS.Step s actor (copied s actor).
Proof.
 intros Different At Pending Held. unfold copied, SS.stopped.
 apply SS.worker; [exact Different|].
 eapply R.stop_tick with (t:=t) (event:=@P.Silent bool unit);
   [exact At|exact Pending| |].
 - change (S.Fits (SS.ref s) actor). unfold S.Fits. rewrite Held. exact I.
 - unfold SS.ref in Held. unfold P.tick. rewrite Held. reflexivity.
Qed.

Theorem settle hash base gate ds jobs s :
 SS.Valid hash base gate ds jobs s -> SS.pc s=SS.Next -> P.Good true (SS.ref s) ->
 exists ticks synced, length ticks<=2 /\ SS.Runs s ticks synced /\
   SS.pc synced=SS.Next /\ CT.stopped W.Value (SS.common synced).
Proof.
 intros Valid At Good.
 unfold P.Good in Good. destruct (P.cell (SS.ref s)) as [v|] eqn:Cell.
 - destruct Good as [Equal _]. subst v. exists [],s.
   split; [repeat constructor|split; [constructor|split; [exact At|exact Cell]]].
 - destruct Good as [actor [Own _]].
   pose proof (SI.old_stop_projection hash base gate ds jobs s Valid
     ltac:(rewrite At;discriminate)) as Invariant.
   destruct (holder s actor Invariant (MQ.absent _ _ _ _ _ _ _ (proj1 Valid)) Own)
      as [t [flag [Different [Task [Pending Held]]]]].
   destruct flag.
   + exists [actor],(released s actor). split; [repeat constructor|split].
     * eapply SS.more; [exact (release _ _ _ Different Task Pending Held)|constructor].
     * split; [exact At|reflexivity].
   + assert (Copied:P.threads (SS.ref (copied s actor)) actor=P.HeldGet true true).
     { unfold copied. rewrite SS.stopped_ref. unfold P.update. cbn [P.threads]. apply P.same. }
     exists [actor;actor],(released (copied s actor) actor). split; [repeat constructor|split].
     * eapply SS.more; [exact (duplicate _ _ _ Different Task Pending Held)|].
       eapply SS.more; [exact (release (copied s actor) actor t Different Task Pending Copied)|constructor].
     * split; [exact At|reflexivity].
Qed.

Definition slots:=CS.slots W.Value.
Definition Cleanup s out:=SS.pc s=SS.Next /\
 if SS.resolveAll s then
   CT.stopped W.Value (SS.common s) /\ CW.Call W.Value 0 (SS.common s) out
 else out=SS.common s.
Definition returned s out:=R.common_changed (SS.view s) out.
Definition Awake (s:R.State):=P.Good true (R.ref s) /\
 (forall actor, M.threads (R.mutex s) actor<>M.Sleeping) /\
 (forall actor birth timing low high,
    R.tasks s actor<>Some (R.task birth (R.Idle timing low high R.Sleeping))).
Definition Readable out:=Forall
 (fun cell=>exists value,SourcePromiseSlots.read D.Slot D.empty cell=Some value) (slots out).

(** The postcondition is also valid for already published slots and
    completed walks containing other promise resolver interleavings. *)
Definition Effects s out:=
 CT.Trace W.Value (SS.common s) out /\ Awake (returned s out) /\
 AH.Good D.Slot (slots out) /\ length (slots out)=length (slots (SS.common s)) /\
 (forall default key value, AH.Read D.Slot default (slots (SS.common s)) key value ->
    AH.Read D.Slot default (slots out) key value) /\
 (SS.resolveAll s=true -> CT.stopped W.Value out /\ Readable out) /\
 (SS.resolveAll s=false -> out=SS.common s).

Theorem effects s out :
 Cleanup s out -> Awake (SS.view s) -> AH.Good D.Slot (slots (SS.common s)) ->
 Effects s out.
Proof.
 intros [_ Branch] Before Good.
 assert (Trace:CT.Trace W.Value (SS.common s) out).
 { destruct (SS.resolveAll s).
   - exact (CW.actual W.Value 0 _ _ (proj1 Branch) (proj2 Branch)).
   - subst out. constructor. }
 destruct (AH.history D.Slot _ _ (CT.projected W.Value _ _ Trace) Good)
   as [Valid [Size Kept]].
 split; [exact Trace|split].
 - rewrite (CT.frame W.Value _ _ Trace). exact Before.
 - split; [exact Valid|split; [exact Size|split; [exact Kept|]]].
   destruct (SS.resolveAll s).
   + destruct Branch as [Stopped [values [Walk Equal]]].
     split; [intros _|discriminate]. split.
     * exact (CT.remains_stopped W.Value _ _ Trace Stopped).
     * subst out. exact (SourcePromiseCleanupObserved.readable D.Slot D.empty 0 _ _ Walk Good).
   + split; [discriminate|intro;exact Branch].
Qed.

(** Every selected primitive before cleanup preserves the promise array.
    This is specific to W, R and SS.  It would fail for an installer that
    had already published, unlike the more general effects theorem. *)
Lemma claim_slots ds hash base gate jobs sharedId noMark before actors after :
 W.Runs ds hash base gate jobs sharedId noMark before actors after ->
 slots (W.common after)=slots (W.common before).
Proof.
 intro Run. induction Run as [s|s actor mid actors after First Rest IH].
 - reflexivity.
 - rewrite IH. destruct First; reflexivity.
Qed.
Lemma worker_slots s actor out : R.Step s actor out ->
 slots (R.common out)=slots (R.common s).
Proof. intro Step. destruct Step; reflexivity. Qed.
Lemma refined_slots before actors after : R.Runs before actors after ->
 slots (R.common after)=slots (R.common before).
Proof.
 intro Run. induction Run as [s|s actor mid actors after First Rest IH].
 - reflexivity.
 - rewrite IH. exact (worker_slots _ _ _ First).
Qed.
Lemma suffix_slots s actor out : SS.Step s actor out ->
 slots (SS.common out)=slots (SS.common s).
Proof.
 intro Step. destruct Step as
 [s raw At Invoke|s raw At Tick|s raw old At Tick|s raw At Request
 |s raw At Acquire|s raw At Unlock|s At|s actor out Nonzero Actual]; try reflexivity.
 exact (worker_slots _ _ _ Actual).
Qed.
Lemma suffix_frame before actors after : SS.Runs before actors after ->
 SS.resolveAll after=SS.resolveAll before /\ SS.site after=SS.site before /\
 slots (SS.common after)=slots (SS.common before).
Proof.
 intro Run. induction Run as [s|s actor mid actors after First Rest IH].
 - repeat split; reflexivity.
 - destruct IH as [Flag [Site Slots]].
   destruct (SS.step_resources _ _ _ First) as [Flag' [Site' _]].
   rewrite Flag, Site, Slots. split; [exact Flag'|split; [exact Site'|exact (suffix_slots _ _ _ First)]].
Qed.
Lemma append before actors mid : SS.Runs before actors mid ->
 forall ticks out, SS.Runs mid ticks out -> SS.Runs before (actors++ticks) out.
Proof.
 intro Run. induction Run as [s|s actor middle actors mid First Rest IH]; intros ticks out Tail.
 - exact Tail.
 - cbn [List.app]. eapply SS.more; [exact First|exact (IH _ _ Tail)].
Qed.

(** This witness executes only actor zero's actual resolve code at each
    slot.  The stored packet is Some empty, distinct from cancellation. *)
Definition Serial n out:=exists cell,
 A.run D.Slot 0 (Some D.empty) (Q.initial D.Slot)=Some cell /\
 Q.stored D.Slot cell=Some (Some D.empty) /\
 Q.threads D.Slot cell 0=Q.Done D.Slot /\ slots out=repeat cell n.

Lemma serial n runtime : slots runtime=repeat (Q.initial D.Slot) n ->
 exists out, CW.Call W.Value 0 runtime out /\ Serial n out.
Proof.
 intro Initial.
 destruct (A.completes D.Slot 0 (Some D.empty) (Q.initial D.Slot)
   eq_refl (or_introl eq_refl)) as [cell [Run [Stored [_ Done]]]].
 pose proof Run as Drive. unfold A.run in Drive.
 destruct (Q.invoke D.Slot 0 (Some D.empty) (Q.initial D.Slot)) as [start|] eqn:Invoke;
   [|discriminate].
 exists (CS.changed W.Value runtime (repeat cell n)). split.
 - exists (repeat cell n). split; [|reflexivity].
   unfold slots in Initial. rewrite Initial. clear Initial.
   induction n as [|n IH].
   + constructor.
   + cbn [repeat]. constructor; [|exact IH].
     exists start. split; [exact Invoke|split; [exact (A.drive_history D.Slot 5 0 _ _ Drive)|exact Done]].
 - exists cell. split; [exact Run|split; [exact Stored|split; [exact Done|reflexivity]]].
Qed.

Lemma prepare hash base gate ds jobs s :
 SS.Valid hash base gate ds jobs s -> SS.pc s=SS.Next -> P.Good true (SS.ref s) ->
 exists ticks synced, length ticks<=2 /\ SS.Runs s ticks synced /\ SS.pc synced=SS.Next /\
 (SS.resolveAll s=true -> CT.stopped W.Value (SS.common synced)) /\
 (SS.resolveAll s=false -> ticks=[] /\ synced=s).
Proof.
 intros Valid At Good. destruct (SS.resolveAll s).
 - destruct (settle _ _ _ _ _ _ Valid At Good) as [ticks [synced [Bound [Run [Next Full]]]]].
   exists ticks,synced. split; [exact Bound|split; [exact Run|split; [exact Next|]]].
   split; [intro;exact Full|discriminate].
 - exists [],s. split; [repeat constructor|split; [constructor|split; [exact At|]]].
   split; [discriminate|intro;split;reflexivity].
Qed.

Theorem initialized_cleanup
 (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs sharedId:nat) (noMark:bool)
 stride programs prior old later entry cleanup caller actors after :
 W.Runs ds hash base gate jobs sharedId noMark
   (W.initial ds hash base gate jobs stride programs) prior old ->
 R.Runs (R.embed old) later entry ->
 SS.Runs (SS.at_set_begin entry cleanup caller) actors after -> SS.pc after=SS.Next ->
 exists ticks synced out, length ticks<=2 /\ SS.Runs after ticks synced /\
 SS.resolveAll synced=cleanup /\ SS.site synced=caller /\
 Cleanup synced out /\ Effects synced out /\
 (cleanup=false -> ticks=[] /\ synced=after /\ out=SS.common after) /\
 (cleanup=true -> Serial (length ds) out).
Proof.
 intros Prefix Later Run Next.
 pose proof (SI.initialized_entry_fit mode fuel pins ds hash parts base gate jobs sharedId
   noMark stride programs prior old later entry cleanup caller Prefix Later) as Valid.
 pose proof (SI.preserved _ _ _ _ _ _ _ _ Run Valid) as AtNext.
 pose proof (NM.no_missed_stop _ _ _ _ _ _ _ _ Run Valid eq_refl Next) as AwakeAtNext.
 destruct (prepare _ _ _ _ _ _ AtNext Next (proj1 AwakeAtNext))
   as [ticks [synced [Bound [Steps [At [Full Skip]]]]]].
 pose proof (append _ _ _ Run _ _ Steps) as Combined.
 pose proof (NM.no_missed_stop _ _ _ _ _ _ _ _ Combined Valid eq_refl At) as Safe.
 destruct (suffix_frame _ _ _ Combined) as [Flag [Site Slots]].
 change (SS.resolveAll synced=cleanup) in Flag.
 change (SS.site synced=caller) in Site.
 change (slots (SS.common synced)=slots (R.common entry)) in Slots.
 rewrite (refined_slots _ _ _ Later), R.embedded_common,
   (claim_slots _ _ _ _ _ _ _ _ _ _ Prefix) in Slots.
 change (slots (SS.common synced)=repeat (Q.initial D.Slot) (length ds)) in Slots.
 assert (Good:AH.Good D.Slot (slots (SS.common synced))).
 { rewrite Slots. apply AH.initial. }
 assert (FlagAfter:SS.resolveAll after=cleanup) by exact (proj1 (suffix_frame _ _ _ Run)).
 destruct cleanup.
 - destruct (serial _ _ Slots) as [out [Calls SerialRun]].
   assert (Executed:Cleanup synced out).
   { split; [exact At|]. rewrite Flag. split; [exact (Full FlagAfter)|exact Calls]. }
   exists ticks,synced,out. split; [exact Bound|split; [exact Steps|split; [exact Flag|]]].
   split; [exact Site|split; [exact Executed|split; [exact (effects _ _ Executed Safe Good)|]]].
   split; [discriminate|intro;exact SerialRun].
 - assert (Executed:Cleanup synced (SS.common synced)).
   { split; [exact At|]. rewrite Flag. reflexivity. }
   exists ticks,synced,(SS.common synced).
   split; [exact Bound|split; [exact Steps|split; [exact Flag|]]].
   split; [exact Site|split; [exact Executed|split; [exact (effects _ _ Executed Safe Good)|]]].
   split; [intro|discriminate]. destruct (Skip FlagAfter) as [Empty Same].
   split; [exact Empty|split; [exact Same|rewrite Same;reflexivity]].
Qed.
End SourceParallelWorkerStopCleanup.
Print Assumptions SourceParallelWorkerStopCleanup.settle.
Print Assumptions SourceParallelWorkerStopCleanup.effects.
Print Assumptions SourceParallelWorkerStopCleanup.initialized_cleanup.
