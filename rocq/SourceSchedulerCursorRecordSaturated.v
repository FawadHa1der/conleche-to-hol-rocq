(** At saturation nextReady still increments its local lo to n+1. This
    actual empty-cursor step invokes no dependency counter and preserves
    all shared references and private queue continuations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerLocalCursor SourceSchedulerBlockOwnership
 SourceSchedulerGlobalSteps SourceSchedulerQueueActorCursorEntry SourceSchedulerCursorRecordTicks
 SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorExecution SourceSchedulerQueueActorRouting
 SourceSchedulerNextReadyControl.
Unset Implicit Arguments.
Module SourceSchedulerCursorRecordSaturated.
Module W:=SourceSchedulerLocalCursor.
Module CE:=SourceSchedulerQueueActorCursorEntry.
Module T:=SourceSchedulerCursorRecordTicks.
Module CT:=SourceSchedulerQueueActorCounterTicks.
Module AX:=SourceSchedulerQueueActorExecution.
Module N:=SourceSchedulerNextReadyControl.
Section Payload.
Context(V:Type).
Theorem step hash base gate ds jobs s who:
 W.blocks(CE.cursor V s)who=(length ds,length ds)->exists out,
 AX.Step V hash base gate ds jobs s out /\
 W.blocks(CE.cursor V out)who=(S(length ds),length ds) /\ T.Stable V s out /\
 T.reference V out=T.reference V s /\ CT.receipts V out=CT.receipts V s /\ T.records V out=T.records V s.
Proof.
 intro Block;exists(T.move V s(W.skip who(CE.cursor V s)));split.
 - apply AX.routing;apply SourceSchedulerQueueActorRouting.scheduler;apply SourceSchedulerGlobalSteps.cursor_skip.
   change(snd(W.blocks(CE.cursor V s)who)<=fst(W.blocks(CE.cursor V s)who));rewrite Block;apply Nat.le_refl.
 - destruct(T.moved V s(W.skip who(CE.cursor V s)))as[Cursor [Frame Records]];split;[rewrite Cursor;unfold W.skip;rewrite Block;cbn[W.blocks];apply SourceSchedulerBlockOwnership.same|].
   split;[exact Frame|split].
   + unfold T.reference;rewrite Cursor;unfold W.skip;rewrite Block;reflexivity.
   + split;[change(CT.receipts V s++nil=CT.receipts V s);apply app_nil_r|exact Records].
Qed.
Theorem source low high n:N.advance n(N.mkState low high N.Claim)(N.Claimed n)=Some(N.mkState(S n)n N.Request).
Proof. apply N.saturated. Qed.
End Payload.
End SourceSchedulerCursorRecordSaturated.
Print Assumptions SourceSchedulerCursorRecordSaturated.step.
