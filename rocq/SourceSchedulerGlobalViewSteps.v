(** Projection rules for common shared-state operations. The views use
    real array cells; changed fields are proved to match their per-record
    scheduler operations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerGlobalState SourceSchedulerGlobalSteps SourceSchedulerCounterCells
 SourceSchedulerCounterArrayCalls SourceSchedulerDeliveredExecution SourceSchedulerReplyMailbox SourceSchedulerReplyMirror
 SourceSchedulerReplySteps SourceSchedulerCallsiteState SourcePublicationScheduler SourcePublicationCountJoin
 SourcePublicationFrameHistory SourceSchedulerCursorCallsite SourceSchedulerLocalCursor SourceTypedRefProtocol SourceTypedRefHistory
 SourceSchedulerCursorCalls SourceInstallPublicationArray SourceReleaseFrameLifecycle SourceSchedulerLabelledRef.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerGlobalViewSteps.
Section Payload.
Context(V:Type).
Theorem together rows n target s cell event out after:
 SourcePublicationScheduler.Step V rows n target(SourceSchedulerGlobalState.program V target s cell)event(SourceSchedulerGlobalState.program V target out after)->
 SourceSchedulerReplySteps.Runs(SourceSchedulerCounterCells.mailbox cell)(SourceSchedulerCallsiteState.emit event[])[](SourceSchedulerCounterCells.mailbox after)->SourceSchedulerReplyMirror.Same(SourceSchedulerCounterCells.counter after)(SourceSchedulerCounterCells.mailbox after)->
 SourceSchedulerDeliveredExecution.Step V rows n target(SourceSchedulerGlobalState.project V target s cell)event None(SourceSchedulerGlobalState.project V target out after).
Proof. intros Program Mail Same;eapply SourceSchedulerDeliveredExecution.advance;[exact Program|exact Mail|exact Same]. Qed.
Theorem single rows n target s event receipt out:SourceSchedulerDeliveredExecution.Step V rows n target s event receipt out->
 SourceSchedulerDeliveredExecution.Runs V rows n target s(SourceSchedulerCallsiteState.emit event[])(SourceSchedulerReplySteps.emit _ receipt[])out.
Proof. intro One;eapply SourceSchedulerDeliveredExecution.more;[exact One|constructor]. Qed.
Theorem publication rows n target s cell key event refs frames:SourceSchedulerGlobalState.Valid V rows n s->
 SourceInstallPublicationArray.Step V(SourceSchedulerGlobalState.records V s)(key,event)refs->SourcePublicationFrameHistory.activate V rows key event(SourceSchedulerGlobalState.frames V s)=Some frames->
 SourcePublicationScheduler.Step V rows n target(SourceSchedulerGlobalState.program V target s cell)None(SourceSchedulerGlobalState.program V target(SourceSchedulerGlobalSteps.published V s key event refs frames)cell).
Proof.
 intros[History _]Run Active.
 pose proof(SourcePublicationCountJoin.activation_stutters V rows(SourceSchedulerGlobalState.publications V s)(SourceSchedulerGlobalState.records V s)(SourceSchedulerGlobalState.frames V s)(SourceSchedulerGlobalState.issues V s)key event refs frames History Run Active)as Mirror.
 unfold SourceSchedulerGlobalState.program,SourceSchedulerGlobalState.selected,SourceSchedulerGlobalState.callsite,SourceSchedulerGlobalState.passed,SourceSchedulerGlobalSteps.published;cbn[SourceSchedulerGlobalState.records SourceSchedulerGlobalState.frames SourceSchedulerGlobalState.cursor SourceSchedulerGlobalState.publications SourceSchedulerGlobalState.issues].
 rewrite Mirror;eapply SourcePublicationScheduler.record_step;[exact Run|exact Active].
Qed.
Theorem claim rows n target s cell owner raw:SourceTypedRefHistory.invoke nat nat owner(SourceTypedRefHistory.ModifyGet(SourceSchedulerCursorCalls.claim n))(SourceSchedulerLocalCursor.reference(SourceSchedulerGlobalState.cursor V s))=Some raw->
 SourcePublicationScheduler.Step V rows n target(SourceSchedulerGlobalState.program V target s cell)None(SourceSchedulerGlobalState.program V target(SourceSchedulerGlobalSteps.walked V s(SourceSchedulerLocalCursor.invoked(SourceSchedulerGlobalState.cursor V s)raw))cell).
Proof.
 intro Run;unfold SourceSchedulerGlobalState.program,SourceSchedulerGlobalState.selected,SourceSchedulerGlobalState.callsite,SourceSchedulerGlobalState.passed,SourceSchedulerGlobalSteps.walked;
 cbn[SourceSchedulerGlobalState.records SourceSchedulerGlobalState.frames SourceSchedulerGlobalState.cursor SourceSchedulerGlobalState.publications SourceSchedulerGlobalState.issues SourceSchedulerLocalCursor.invoked SourceSchedulerLocalCursor.used].
 eapply SourcePublicationScheduler.cursor_step;[eapply SourceSchedulerCursorCallsite.claim;exact Run|reflexivity|reflexivity].
Qed.
Theorem cursor_tick rows n target s cell owner raw event:SourceTypedRefProtocol.tick owner(SourceSchedulerLocalCursor.reference(SourceSchedulerGlobalState.cursor V s))=Some(raw,event)->
 SourcePublicationScheduler.Step V rows n target(SourceSchedulerGlobalState.program V target s cell)None(SourceSchedulerGlobalState.program V target(SourceSchedulerGlobalSteps.walked V s(SourceSchedulerLocalCursor.ticked(SourceSchedulerGlobalState.cursor V s)raw event))cell).
Proof.
 intro Run;unfold SourceSchedulerGlobalState.program,SourceSchedulerGlobalState.selected,SourceSchedulerGlobalState.callsite,SourceSchedulerGlobalState.passed,SourceSchedulerGlobalSteps.walked;
 cbn[SourceSchedulerGlobalState.records SourceSchedulerGlobalState.frames SourceSchedulerGlobalState.cursor SourceSchedulerGlobalState.publications SourceSchedulerGlobalState.issues].
 rewrite SourceSchedulerCursorCallsite.tick_used;eapply SourcePublicationScheduler.cursor_step;[eapply SourceSchedulerCursorCallsite.cursor_tick;exact Run|reflexivity|reflexivity].
Qed.
Theorem skip rows n target s cell owner:snd(SourceSchedulerLocalCursor.blocks(SourceSchedulerGlobalState.cursor V s)owner)<=fst(SourceSchedulerLocalCursor.blocks(SourceSchedulerGlobalState.cursor V s)owner)->
 SourcePublicationScheduler.Step V rows n target(SourceSchedulerGlobalState.program V target s cell)None(SourceSchedulerGlobalState.program V target(SourceSchedulerGlobalSteps.walked V s(SourceSchedulerLocalCursor.skip owner(SourceSchedulerGlobalState.cursor V s)))cell).
Proof.
 intro Empty;unfold SourceSchedulerGlobalState.program,SourceSchedulerGlobalState.selected,SourceSchedulerGlobalState.callsite,SourceSchedulerGlobalState.passed,SourceSchedulerGlobalSteps.walked;
 cbn[SourceSchedulerGlobalState.records SourceSchedulerGlobalState.frames SourceSchedulerGlobalState.cursor SourceSchedulerGlobalState.publications SourceSchedulerGlobalState.issues].
 rewrite SourceSchedulerCursorCallsite.skip_used;eapply SourcePublicationScheduler.cursor_step;[eapply SourceSchedulerCursorCallsite.skip;exact Empty|reflexivity|reflexivity].
Qed.
Theorem consumed_target rows n target s cell owner local after:SourceSchedulerGlobalState.Valid V rows n s->
 SourceSchedulerLocalCursor.consume owner(SourceSchedulerGlobalState.cursor V s)=Some(local,target)->SourceSchedulerLabelledRef.invoke owner(Some target)(SourceSchedulerCounterCells.counter cell)=Some(SourceSchedulerCounterCells.counter after)->
 SourcePublicationScheduler.Step V rows n target(SourceSchedulerGlobalState.program V target s cell)(Some SourceTypedRefProtocol.Silent)
 (SourceSchedulerGlobalState.program V target(SourceSchedulerGlobalSteps.walked V(SourceSchedulerGlobalSteps.replaced V s target after)local)after).
Proof.
 intros[_[Cursor _]]Take Call.
 pose proof(proj2(proj2(proj2(SourceSchedulerLocalCursor.taken n(SourceSchedulerGlobalState.cursor V s)owner local target Cursor Take))))as Used.
 unfold SourceSchedulerGlobalState.program,SourceSchedulerGlobalState.selected,SourceSchedulerGlobalState.callsite,SourceSchedulerGlobalState.passed,SourceSchedulerGlobalSteps.walked,SourceSchedulerGlobalSteps.replaced;
 cbn[SourceSchedulerGlobalState.records SourceSchedulerGlobalState.frames SourceSchedulerGlobalState.cursor SourceSchedulerGlobalState.publications SourceSchedulerGlobalState.issues].
 rewrite Used;cbn[existsb];rewrite Nat.eqb_refl;cbn[orb].
 eapply SourcePublicationScheduler.cursor_step;[eapply SourceSchedulerCursorCallsite.consume_target;[exact Take|exact Call]|reflexivity|reflexivity].
Qed.
Theorem consumed_other rows n target s cell owner local key after:SourceSchedulerGlobalState.Valid V rows n s->key<>target->
 SourceSchedulerLocalCursor.consume owner(SourceSchedulerGlobalState.cursor V s)=Some(local,key)->
 SourcePublicationScheduler.Step V rows n target(SourceSchedulerGlobalState.program V target s cell)None
 (SourceSchedulerGlobalState.program V target(SourceSchedulerGlobalSteps.walked V(SourceSchedulerGlobalSteps.replaced V s key after)local)cell).
Proof.
 intros[_[Cursor _]]Different Take.
 pose proof(proj2(proj2(proj2(SourceSchedulerLocalCursor.taken n(SourceSchedulerGlobalState.cursor V s)owner local key Cursor Take))))as Used.
 assert(Test:(target=?key)=false)by(apply Nat.eqb_neq;congruence).
 unfold SourceSchedulerGlobalState.program,SourceSchedulerGlobalState.selected,SourceSchedulerGlobalState.callsite,SourceSchedulerGlobalState.passed,SourceSchedulerGlobalSteps.walked,SourceSchedulerGlobalSteps.replaced;
 cbn[SourceSchedulerGlobalState.records SourceSchedulerGlobalState.frames SourceSchedulerGlobalState.cursor SourceSchedulerGlobalState.publications SourceSchedulerGlobalState.issues].
 rewrite Used;cbn[existsb];rewrite Test;cbn[orb].
 eapply SourcePublicationScheduler.cursor_step;[eapply SourceSchedulerCursorCallsite.consume_other;[exact Different|exact Take]|reflexivity|reflexivity].
Qed.
End Payload.
End SourceSchedulerGlobalViewSteps.
Print Assumptions SourceSchedulerGlobalViewSteps.consumed_target.
