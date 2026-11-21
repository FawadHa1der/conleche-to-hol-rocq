(** Count operations in the shared array refine the target view, while
    operations at other indices leave its actual count cell unchanged. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerGlobalState SourceSchedulerGlobalSteps SourceSchedulerGlobalViewSteps
 SourceSchedulerCounterCells SourceSchedulerCounterCellSteps SourceSchedulerLabelledRef SourceSchedulerReplySteps
 SourceSchedulerReplyMirror SourceSchedulerDeliveredExecution SourcePublicationScheduler SourceReleaseFrameLifecycle
 SourceSchedulerCursorCallsite SourceSchedulerCallsiteState SourceTypedRefProtocol.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerGlobalCountViews.
Section Payload.
Context(V:Type).
Theorem unmodified rows n target s cell out:SourceSchedulerCounterCells.Valid cell->
 SourcePublicationScheduler.Step V rows n target(SourceSchedulerGlobalState.program V target s cell)None(SourceSchedulerGlobalState.program V target out cell)->
 SourceSchedulerDeliveredExecution.Step V rows n target(SourceSchedulerGlobalState.project V target s cell)None None(SourceSchedulerGlobalState.project V target out cell).
Proof.
 intros[Same _]Program;eapply SourceSchedulerGlobalViewSteps.together;[exact Program|constructor|exact Same].
Qed.
Theorem called rows n target s cell owner token out after:SourceSchedulerCounterCells.Valid cell->SourceSchedulerCounterCells.request owner token cell=Some after->
 SourcePublicationScheduler.Step V rows n target(SourceSchedulerGlobalState.program V target s cell)(Some SourceTypedRefProtocol.Silent)(SourceSchedulerGlobalState.program V target out after)->
 SourceSchedulerDeliveredExecution.Step V rows n target(SourceSchedulerGlobalState.project V target s cell)(Some SourceTypedRefProtocol.Silent)None(SourceSchedulerGlobalState.project V target out after).
Proof.
 intros Before Run Program;destruct(SourceSchedulerCounterCellSteps.request owner token cell after Before Run)as[After[Call Mail]].
 eapply SourceSchedulerGlobalViewSteps.together;[exact Program| |exact(proj1 After)].
 eapply SourceSchedulerReplySteps.more with(event:=Some SourceTypedRefProtocol.Silent)(receipt:=None);[eapply SourceSchedulerReplySteps.call;exact Mail|constructor].
Qed.
Theorem advanced rows n target s cell owner out after event:SourceSchedulerCounterCells.Valid cell->SourceSchedulerCounterCells.advance owner cell=Some(after,event)->
 SourcePublicationScheduler.Step V rows n target(SourceSchedulerGlobalState.program V target s cell)(Some event)(SourceSchedulerGlobalState.program V target out after)->
 SourceSchedulerDeliveredExecution.Step V rows n target(SourceSchedulerGlobalState.project V target s cell)(Some event)None(SourceSchedulerGlobalState.project V target out after).
Proof.
 intros Before Run Program;destruct(SourceSchedulerCounterCellSteps.advance owner cell after event Before Run)as[After[Call Mail]].
 eapply SourceSchedulerGlobalViewSteps.together;[exact Program| |exact(proj1 After)].
 eapply SourceSchedulerReplySteps.more with(event:=Some event)(receipt:=None);[eapply SourceSchedulerReplySteps.tick;exact Mail|constructor].
Qed.
Theorem release_target rows n target s cell owner parent frames after:SourceReleaseFrameLifecycle.issue parent(SourceSchedulerGlobalState.frames V s)=Some(frames,target)->
 SourceSchedulerLabelledRef.invoke owner(Some parent)(SourceSchedulerCounterCells.counter cell)=Some(SourceSchedulerCounterCells.counter after)->
 SourcePublicationScheduler.Step V rows n target(SourceSchedulerGlobalState.program V target s cell)(Some SourceTypedRefProtocol.Silent)(SourceSchedulerGlobalState.program V target(SourceSchedulerGlobalSteps.released V s parent target frames after)after).
Proof.
 intros Issue Call;unfold SourceSchedulerGlobalState.program,SourceSchedulerGlobalState.selected,SourceSchedulerGlobalState.callsite,SourceSchedulerGlobalState.passed,SourceSchedulerGlobalSteps.released;
 cbn[SourceSchedulerGlobalState.records SourceSchedulerGlobalState.frames SourceSchedulerGlobalState.cursor SourceSchedulerGlobalState.publications SourceSchedulerGlobalState.issues].
 eapply SourcePublicationScheduler.target_step;[exact Issue|exact Call].
Qed.
Theorem release_other rows n target s cell parent key frames after:key<>target->SourceReleaseFrameLifecycle.issue parent(SourceSchedulerGlobalState.frames V s)=Some(frames,key)->
 SourcePublicationScheduler.Step V rows n target(SourceSchedulerGlobalState.program V target s cell)None(SourceSchedulerGlobalState.program V target(SourceSchedulerGlobalSteps.released V s parent key frames after)cell).
Proof.
 intros Different Issue;unfold SourceSchedulerGlobalState.program,SourceSchedulerGlobalState.selected,SourceSchedulerGlobalState.callsite,SourceSchedulerGlobalState.passed,SourceSchedulerGlobalSteps.released;
 cbn[SourceSchedulerGlobalState.records SourceSchedulerGlobalState.frames SourceSchedulerGlobalState.cursor SourceSchedulerGlobalState.publications SourceSchedulerGlobalState.issues].
 eapply SourcePublicationScheduler.other_step;[exact Different|exact Issue].
Qed.
Theorem read rows n target s cell owner after:SourceSchedulerLabelledRef.invoke owner None(SourceSchedulerCounterCells.counter cell)=Some(SourceSchedulerCounterCells.counter after)->
 SourcePublicationScheduler.Step V rows n target(SourceSchedulerGlobalState.program V target s cell)(Some SourceTypedRefProtocol.Silent)(SourceSchedulerGlobalState.program V target(SourceSchedulerGlobalSteps.replaced V s target after)after).
Proof.
 intro Call;unfold SourceSchedulerGlobalState.program,SourceSchedulerGlobalState.selected,SourceSchedulerGlobalState.callsite,SourceSchedulerGlobalState.passed,SourceSchedulerGlobalSteps.replaced;
 cbn[SourceSchedulerGlobalState.records SourceSchedulerGlobalState.frames SourceSchedulerGlobalState.cursor SourceSchedulerGlobalState.publications SourceSchedulerGlobalState.issues].
 eapply SourcePublicationScheduler.cursor_step;[eapply SourceSchedulerCursorCallsite.scheduler_step;[eapply SourceSchedulerCallsiteState.read_call;exact Call|reflexivity]|reflexivity|reflexivity].
Qed.
Theorem tick rows n target s cell owner after event:SourceSchedulerLabelledRef.advance owner(SourceSchedulerCounterCells.counter cell)=Some(SourceSchedulerCounterCells.counter after,event)->
 SourcePublicationScheduler.Step V rows n target(SourceSchedulerGlobalState.program V target s cell)(Some event)(SourceSchedulerGlobalState.program V target(SourceSchedulerGlobalSteps.replaced V s target after)after).
Proof.
 intro Tick;unfold SourceSchedulerGlobalState.program,SourceSchedulerGlobalState.selected,SourceSchedulerGlobalState.callsite,SourceSchedulerGlobalState.passed,SourceSchedulerGlobalSteps.replaced;
 cbn[SourceSchedulerGlobalState.records SourceSchedulerGlobalState.frames SourceSchedulerGlobalState.cursor SourceSchedulerGlobalState.publications SourceSchedulerGlobalState.issues].
 eapply SourcePublicationScheduler.cursor_step;[eapply SourceSchedulerCursorCallsite.scheduler_step;[eapply SourceSchedulerCallsiteState.advance;exact Tick|reflexivity]|reflexivity|reflexivity].
Qed.
Theorem receive rows n target s cell owner after index ready:SourceSchedulerCounterCells.Valid cell->SourceSchedulerCounterCells.deliver owner cell=Some(after,(index,ready))->
 SourceSchedulerDeliveredExecution.Step V rows n target(SourceSchedulerGlobalState.project V target s cell)None(Some(index,ready))(SourceSchedulerGlobalState.project V target(SourceSchedulerGlobalSteps.replaced V s target after)after).
Proof.
 intros Before Take;destruct(SourceSchedulerCounterCellSteps.deliver owner cell after index ready Before Take)as[After[Same Mail]].
 unfold SourceSchedulerGlobalState.project,SourceSchedulerGlobalState.program,SourceSchedulerGlobalState.selected,SourceSchedulerGlobalState.callsite,SourceSchedulerGlobalState.passed,SourceSchedulerGlobalSteps.replaced;
 cbn[SourceSchedulerGlobalState.records SourceSchedulerGlobalState.frames SourceSchedulerGlobalState.cursor SourceSchedulerGlobalState.publications SourceSchedulerGlobalState.issues];rewrite Same.
 eapply SourceSchedulerDeliveredExecution.receive;exact Mail.
Qed.
Theorem invisible target s cell key after:SourceSchedulerGlobalState.project V target(SourceSchedulerGlobalSteps.replaced V s key after)cell=SourceSchedulerGlobalState.project V target s cell.
Proof. reflexivity. Qed.
End Payload.
End SourceSchedulerGlobalCountViews.
Print Assumptions SourceSchedulerGlobalCountViews.called.
Print Assumptions SourceSchedulerGlobalCountViews.receive.
