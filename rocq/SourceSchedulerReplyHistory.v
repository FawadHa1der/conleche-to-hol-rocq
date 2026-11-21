(** Delivered counter replies have distinct actual release indices and
    their booleans are exactly the observed counter answers at those indices. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerReplyMailbox SourceSchedulerReplySteps
 SourceSchedulerCountHistory SourceSchedulerCountReplies SourceTypedRefProtocol.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerReplyHistory.
Import SourceSchedulerReplyMailbox.
Lemma prefix_read(X:Type)(xs ys:list X)key value:nth_error xs key=Some value->nth_error(xs++ys)key=Some value.
Proof.
 intro Read;rewrite nth_error_app1;[exact Read|apply nth_error_Some;rewrite Read;discriminate].
Qed.
Definition Supported values receipts:=Forall(fun receipt:nat*bool=>nth_error values(fst receipt)=Some(snd receipt))receipts.
Theorem preserved s events receipts out:SourceSchedulerReplySteps.Runs s events receipts out->Valid s->
 Valid out /\ SourceSchedulerCountHistory.Runs(reference s)events(reference out) /\
 answers out=answers s++SourceSchedulerCountReplies.answers events /\
 delivered out=rev(map fst receipts)++delivered s /\ Supported(answers out)receipts.
Proof.
 intro Run;induction Run as[s|s event receipt mid events receipts out First Rest IH];intro Before.
 - split;[exact Before|split;[constructor|split;[rewrite app_nil_r;reflexivity|split;[reflexivity|constructor]]]].
 - destruct(SourceSchedulerReplySteps.outputs s event receipt mid First)as[OneAnswers OneDelivered].
   destruct(IH(SourceSchedulerReplySteps.invariant s event receipt mid Before First))as[After[Trace[Answers[Delivered Support]]]].
   split;[exact After|split].
   + pose proof(SourceSchedulerReplySteps.projection s event receipt mid First)as One;destruct event;cbn[SourceSchedulerReplySteps.emit].
     * eapply SourceSchedulerCountHistory.more;[exact One|exact Trace].
     * rewrite One;exact Trace.
   + split.
     * rewrite Answers,OneAnswers,SourceSchedulerReplySteps.answer_events,app_assoc;reflexivity.
     * split.
       -- rewrite Delivered,OneDelivered;destruct receipt as[[key ready]|];cbn[SourceSchedulerReplySteps.emit SourceSchedulerReplySteps.indices map rev app].
          ++ rewrite<-app_assoc;reflexivity.
          ++ reflexivity.
       -- destruct receipt as[[key ready]|];cbn[SourceSchedulerReplySteps.emit];[constructor;[|exact Support]|exact Support].
          cbn[fst snd];rewrite Answers,OneAnswers;apply prefix_read,prefix_read.
          exact(SourceSchedulerReplySteps.receipt_supported s event(Some(key,ready))mid Before First key ready eq_refl).
Qed.
Theorem initialized count events receipts out:SourceSchedulerReplySteps.Runs(initial count)events receipts out->
 Valid out /\ SourceSchedulerCountHistory.Runs(SourceTypedRefProtocol.initial count)events(reference out) /\
 answers out=SourceSchedulerCountReplies.answers events /\ NoDup(map fst receipts) /\
 Supported(SourceSchedulerCountReplies.answers events)receipts.
Proof.
 intro Run;destruct(preserved _ _ _ _ Run(SourceSchedulerReplyMailbox.initialized count))as[After[Trace[Answers[Delivered Support]]]].
 cbn[initial reference answers delivered app]in Trace,Answers,Delivered.
 split;[exact After|split;[exact Trace|split;[exact Answers|split]]].
 - destruct After as[[Unique Rest]Aligned];rewrite Delivered,app_nil_r in Unique.
   apply NoDup_rev in Unique;rewrite rev_involutive in Unique;exact Unique.
 - rewrite<-Answers;exact Support.
Qed.
End SourceSchedulerReplyHistory.
Print Assumptions SourceSchedulerReplyHistory.initialized.
