(** Publication-count monotonicity through the real deferred queue.
    Enqueue, pop, tree/count ticks and unlock retain the global publication
    ledger. Equal ledger lengths therefore rule out record changes, including
    changes hidden between equal record endpoints. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceSchedulerPublicationMeasure SourceSchedulerGlobalState SourceSchedulerRawDeferredState
 SourceSchedulerRawDeferredExecution SourceSchedulerRawDeferredFinish SourceSchedulerRoutedState
 SourceSchedulerQueueActorEnqueueFrames SourceSchedulerQueueActorPopFrames SourceSchedulerDeferredLock.
Unset Implicit Arguments.
Module SourceSchedulerRawPublicationMeasure.
Section Payload.
Context(V:Type).
Definition scheduler s:=SourceSchedulerRoutedState.scheduler V(SourceSchedulerRawDeferredState.routing V s).
Definition size s:=length(SourceSchedulerGlobalState.publications V(scheduler s)).
Definition records s:=SourceSchedulerGlobalState.records V(scheduler s).
Theorem step hash base gate ds jobs before after:SourceSchedulerRawDeferredExecution.Step V hash base gate ds jobs before after->
 size before<=size after /\ (size before=size after->records after=records before).
Proof.
 intro Run;destruct Run as[s event receipt out destination One|s who|s who kept items out Idle Own Layout Call|s who out Idle Own Call|s next Actual|s who tx out Busy Call].
 - exact(SourceSchedulerPublicationMeasure.step V _ _ _ _ _ _ One).
 - split;[apply Nat.le_refl|intro;reflexivity].
 - assert(Same:scheduler out=scheduler s)by(exact(proj1(SourceSchedulerQueueActorEnqueueFrames.entry V who kept items s out Call))).
   unfold size,records;rewrite Same;split;[apply Nat.le_refl|intro;reflexivity].
 - assert(Same:scheduler out=scheduler s)by(exact(proj1(SourceSchedulerQueueActorPopFrames.entry V who s out Call))).
   unfold size,records;rewrite Same;split;[apply Nat.le_refl|intro;reflexivity].
 - split;[apply Nat.le_refl|intro;reflexivity].
 - unfold SourceSchedulerRawDeferredFinish.finish in Call;destruct(SourceSchedulerDeferredLock.finish who _)as[raw|];[|discriminate].
   injection Call as Equal;subst out;split;[apply Nat.le_refl|intro;reflexivity].
Qed.
Theorem history hash base gate ds jobs before after:SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs before after->
 size before<=size after /\ (size before=size after->records after=records before).
Proof.
 intro Run;induction Run as[s|s mid out First Rest[GrowRest FrameRest]].
 - split;[apply Nat.le_refl|intro;reflexivity].
 - destruct(step hash base gate ds jobs s mid First)as[GrowFirst FrameFirst];split;[lia|intro Equal].
   assert(FirstEqual:size s=size mid)by lia;assert(RestEqual:size mid=size out)by lia.
   rewrite(FrameRest RestEqual);exact(FrameFirst FirstEqual).
Qed.
End Payload.
End SourceSchedulerRawPublicationMeasure.
