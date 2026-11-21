(** Every operation on the shared scheduler projects to a checked
    delivered execution for each actual array cell. Other indices may
    interleave freely; projection is proved rather than supplied. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerGlobalState SourceSchedulerGlobalSteps SourceSchedulerGlobalPreservation
 SourceSchedulerGlobalViewSteps SourceSchedulerGlobalCountViews SourceSchedulerCounterCells SourceSchedulerCounterCellSteps
 SourceSchedulerCounterArrayCalls SourceSchedulerDeliveredExecution SourceSchedulerCallsiteState SourceSchedulerReplySteps.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerGlobalProjection.
Section Payload.
Context(V:Type).
Theorem one rows n target s event receipt out focus:SourceSchedulerGlobalState.Valid V rows n s->SourceSchedulerGlobalSteps.Step V rows n s event receipt out->
 nth_error(SourceSchedulerGlobalState.counts V s)target=Some focus->exists after,nth_error(SourceSchedulerGlobalState.counts V out)target=Some after /\
 SourceSchedulerDeliveredExecution.Runs V rows n target(SourceSchedulerGlobalState.project V target s focus)(SourceSchedulerCallsiteState.emit(SourceSchedulerGlobalSteps.select _ target event)[])(SourceSchedulerReplySteps.emit _ (SourceSchedulerGlobalSteps.select _ target receipt)[])(SourceSchedulerGlobalState.project V target out after).
Proof.
 intros Before Run At;assert(Good:SourceSchedulerCounterCells.Valid focus)by(exact(SourceSchedulerCounterArrayCalls.member _ _ _ (proj1(proj2(proj2 Before)))At)).
 destruct Run as[s key event refs frames Publish Activate|s owner raw Call|s owner raw event Tick|
 s owner local key cell after Take Here Call|s owner Empty|s owner parent key frames cell after Issue Here Call|
 s owner key cell after Here Call|s owner key cell after event Here Tick|s owner key cell after index ready Here Take].
 - exists focus;split;[exact At|].
   eapply SourceSchedulerGlobalViewSteps.single,SourceSchedulerGlobalCountViews.unmodified;[exact Good|eapply SourceSchedulerGlobalViewSteps.publication;[exact Before|exact Publish|exact Activate]].
 - exists focus;split;[exact At|].
   eapply SourceSchedulerGlobalViewSteps.single,SourceSchedulerGlobalCountViews.unmodified;[exact Good|eapply SourceSchedulerGlobalViewSteps.claim;exact Call].
 - exists focus;split;[exact At|].
   eapply SourceSchedulerGlobalViewSteps.single,SourceSchedulerGlobalCountViews.unmodified;[exact Good|eapply SourceSchedulerGlobalViewSteps.cursor_tick;exact Tick].
 - destruct(Nat.eq_dec key target)as[Equal|Different].
   + subst key;assert(Equal:cell=focus)by congruence;subst cell.
     exists after;split;[cbn[SourceSchedulerGlobalSteps.walked SourceSchedulerGlobalSteps.replaced SourceSchedulerGlobalState.counts];eapply SourceSchedulerCounterArrayCalls.same;exact At|].
     cbn[SourceSchedulerGlobalSteps.select];rewrite Nat.eqb_refl;eapply SourceSchedulerGlobalViewSteps.single,SourceSchedulerGlobalCountViews.called;[exact Good|exact Call|].
     eapply SourceSchedulerGlobalViewSteps.consumed_target;[exact Before|exact Take|exact(proj1(proj2(SourceSchedulerCounterCellSteps.request owner(Some target)focus after Good Call)))].
   + exists focus;split;[cbn[SourceSchedulerGlobalSteps.walked SourceSchedulerGlobalSteps.replaced SourceSchedulerGlobalState.counts];rewrite SourceSchedulerCounterArrayCalls.other;[exact At|congruence]|].
     assert(Test:(target=?key)=false)by(apply Nat.eqb_neq;congruence).
     cbn[SourceSchedulerGlobalSteps.select];rewrite Test;eapply SourceSchedulerGlobalViewSteps.single,SourceSchedulerGlobalCountViews.unmodified;[exact Good|].
     eapply SourceSchedulerGlobalViewSteps.consumed_other;[exact Before|exact Different|exact Take].
 - exists focus;split;[exact At|].
   eapply SourceSchedulerGlobalViewSteps.single,SourceSchedulerGlobalCountViews.unmodified;[exact Good|eapply SourceSchedulerGlobalViewSteps.skip;exact Empty].
 - destruct(Nat.eq_dec key target)as[Equal|Different].
   + subst key;assert(Equal:cell=focus)by congruence;subst cell.
     exists after;split;[cbn[SourceSchedulerGlobalSteps.released SourceSchedulerGlobalState.counts];eapply SourceSchedulerCounterArrayCalls.same;exact At|].
     cbn[SourceSchedulerGlobalSteps.select];rewrite Nat.eqb_refl;eapply SourceSchedulerGlobalViewSteps.single,SourceSchedulerGlobalCountViews.called;[exact Good|exact Call|].
     eapply SourceSchedulerGlobalCountViews.release_target;[exact Issue|exact(proj1(proj2(SourceSchedulerCounterCellSteps.request owner(Some parent)focus after Good Call)))].
   + exists focus;split;[cbn[SourceSchedulerGlobalSteps.released SourceSchedulerGlobalState.counts];rewrite SourceSchedulerCounterArrayCalls.other;[exact At|congruence]|].
     assert(Test:(target=?key)=false)by(apply Nat.eqb_neq;congruence).
     cbn[SourceSchedulerGlobalSteps.select];rewrite Test;eapply SourceSchedulerGlobalViewSteps.single,SourceSchedulerGlobalCountViews.unmodified;[exact Good|].
     eapply SourceSchedulerGlobalCountViews.release_other;[exact Different|exact Issue].
 - destruct(Nat.eq_dec key target)as[Equal|Different].
   + subst key;assert(Equal:cell=focus)by congruence;subst cell.
     exists after;split;[cbn[SourceSchedulerGlobalSteps.replaced SourceSchedulerGlobalState.counts];eapply SourceSchedulerCounterArrayCalls.same;exact At|].
     cbn[SourceSchedulerGlobalSteps.select];rewrite Nat.eqb_refl;eapply SourceSchedulerGlobalViewSteps.single,SourceSchedulerGlobalCountViews.called;[exact Good|exact Call|].
     eapply SourceSchedulerGlobalCountViews.read;exact(proj1(proj2(SourceSchedulerCounterCellSteps.request owner None focus after Good Call))).
   + exists focus;split;[cbn[SourceSchedulerGlobalSteps.replaced SourceSchedulerGlobalState.counts];rewrite SourceSchedulerCounterArrayCalls.other;[exact At|congruence]|].
     assert(Test:(target=?key)=false)by(apply Nat.eqb_neq;congruence).
     cbn[SourceSchedulerGlobalSteps.select];rewrite Test;rewrite SourceSchedulerGlobalCountViews.invisible;constructor.
 - destruct(Nat.eq_dec key target)as[Equal|Different].
   + subst key;assert(Equal:cell=focus)by congruence;subst cell.
     exists after;split;[cbn[SourceSchedulerGlobalSteps.replaced SourceSchedulerGlobalState.counts];eapply SourceSchedulerCounterArrayCalls.same;exact At|].
     cbn[SourceSchedulerGlobalSteps.select];rewrite Nat.eqb_refl;eapply SourceSchedulerGlobalViewSteps.single,SourceSchedulerGlobalCountViews.advanced;[exact Good|exact Tick|].
     eapply SourceSchedulerGlobalCountViews.tick;exact(proj1(proj2(SourceSchedulerCounterCellSteps.advance owner focus after event Good Tick))).
   + exists focus;split;[cbn[SourceSchedulerGlobalSteps.replaced SourceSchedulerGlobalState.counts];rewrite SourceSchedulerCounterArrayCalls.other;[exact At|congruence]|].
     assert(Test:(target=?key)=false)by(apply Nat.eqb_neq;congruence).
     cbn[SourceSchedulerGlobalSteps.select];rewrite Test;rewrite SourceSchedulerGlobalCountViews.invisible;constructor.
 - destruct(Nat.eq_dec key target)as[Equal|Different].
   + subst key;assert(Equal:cell=focus)by congruence;subst cell.
     exists after;split;[cbn[SourceSchedulerGlobalSteps.replaced SourceSchedulerGlobalState.counts];eapply SourceSchedulerCounterArrayCalls.same;exact At|].
     cbn[SourceSchedulerGlobalSteps.select];rewrite Nat.eqb_refl;eapply SourceSchedulerGlobalViewSteps.single,SourceSchedulerGlobalCountViews.receive;[exact Good|exact Take].
   + exists focus;split;[cbn[SourceSchedulerGlobalSteps.replaced SourceSchedulerGlobalState.counts];rewrite SourceSchedulerCounterArrayCalls.other;[exact At|congruence]|].
     assert(Test:(target=?key)=false)by(apply Nat.eqb_neq;congruence).
     cbn[SourceSchedulerGlobalSteps.select];rewrite Test;rewrite SourceSchedulerGlobalCountViews.invisible;constructor.
Qed.
Fixpoint selected(X:Type)target(events:list(nat*X)):=match events with
 |[]=>[]|(key,value)::rest=>if target=?key then value::selected X target rest else selected X target rest end.
Lemma selected_emit(X:Type)target event events:selected X target(SourceSchedulerGlobalSteps.emit _ event events)=
 SourceSchedulerGlobalSteps.emit X(SourceSchedulerGlobalSteps.select X target event)(selected X target events).
Proof. destruct event as[[key value]|];[cbn[SourceSchedulerGlobalSteps.emit SourceSchedulerGlobalSteps.select selected];destruct(target=?key);reflexivity|reflexivity]. Qed.
Lemma append rows n target s events receipts mid tail replies out:SourceSchedulerDeliveredExecution.Runs V rows n target s events receipts mid->
 SourceSchedulerDeliveredExecution.Runs V rows n target mid tail replies out->SourceSchedulerDeliveredExecution.Runs V rows n target s(events++tail)(receipts++replies)out.
Proof.
 intro Run;induction Run as[s|s event receipt mid events receipts last First Rest IH];intro Tail;[exact Tail|].
 replace(SourceSchedulerCallsiteState.emit event events++tail)with(SourceSchedulerCallsiteState.emit event(events++tail))by(destruct event;reflexivity).
 replace(SourceSchedulerReplySteps.emit _ receipt receipts++replies)with(SourceSchedulerReplySteps.emit _ receipt(receipts++replies))by(destruct receipt;reflexivity).
 eapply SourceSchedulerDeliveredExecution.more;[exact First|apply IH;exact Tail].
Qed.
Theorem history rows n target s events receipts out:SourceSchedulerGlobalSteps.Runs V rows n s events receipts out->SourceSchedulerGlobalState.Valid V rows n s->
 forall focus,nth_error(SourceSchedulerGlobalState.counts V s)target=Some focus->exists after,nth_error(SourceSchedulerGlobalState.counts V out)target=Some after /\
 SourceSchedulerDeliveredExecution.Runs V rows n target(SourceSchedulerGlobalState.project V target s focus)(selected _ target events)(selected _ target receipts)(SourceSchedulerGlobalState.project V target out after).
Proof.
 intro Run;induction Run as[s|s event receipt mid events receipts out First Rest IH];intros Before focus At.
 - exists focus;split;[exact At|constructor].
 - destruct(one rows n target s event receipt mid focus Before First At)as[next[Next Head]].
   destruct(IH(SourceSchedulerGlobalPreservation.one V rows n s event receipt mid Before First)next Next)as[after[After Tail]].
   exists after;split;[exact After|rewrite !selected_emit].
   replace(SourceSchedulerGlobalSteps.emit _ (SourceSchedulerGlobalSteps.select _ target event)(selected _ target events))with(SourceSchedulerCallsiteState.emit(SourceSchedulerGlobalSteps.select _ target event)[]++selected _ target events)by(destruct(SourceSchedulerGlobalSteps.select _ target event);reflexivity).
   replace(SourceSchedulerGlobalSteps.emit _ (SourceSchedulerGlobalSteps.select _ target receipt)(selected _ target receipts))with(SourceSchedulerReplySteps.emit _ (SourceSchedulerGlobalSteps.select _ target receipt)[]++selected _ target receipts)by(destruct(SourceSchedulerGlobalSteps.select _ target receipt);reflexivity).
   eapply append;[exact Head|exact Tail].
Qed.
End Payload.
End SourceSchedulerGlobalProjection.
Print Assumptions SourceSchedulerGlobalProjection.history.
