(** A resumed get reply originates in that pending invocation's actual
    read release. Other callers and delayed resumption cannot supply an
    old returned value or fabricate a response. *)
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefThreadFrames SourceTypedRefAwait.
Unset Implicit Arguments.
Module SourceTypedRefReadOrigin.
Import SourceTypedRefProtocol.
Section Values.
Context(V R:Type).
Lemma completed(s:State V R)who out event value:
 SourceTypedRefAwait.Fits V R(SourceTypedRefAwait.Get V R)(threads s who)->
 tick who s=Some(out,event)->threads out who=Returned(inl value)->event=Read who value.
Proof.
 intros Fit Tick Reply;unfold tick in Tick;destruct(threads s who)as[| |f|held copied|f held|answer|next]eqn:Phase;
 try discriminate;try contradiction.
 - destruct(cell s);injection Tick as Out Event;subst out event.
   + cbn[threads]in Reply;rewrite same in Reply;discriminate.
   + rewrite Phase in Reply;discriminate.
 - destruct copied;injection Tick as Out Event;subst out event.
   + cbn[threads]in Reply;rewrite same in Reply;injection Reply as Equal;subst held;reflexivity.
   + unfold update in Reply;cbn[threads]in Reply;rewrite same in Reply;discriminate.
Qed.
Lemma produced s who out value:
 SourceTypedRefAwait.Step V R(SourceTypedRefAwait.Get V R)who s out->
 SourceTypedRefAwait.Fits V R(SourceTypedRefAwait.Get V R)(threads s who)->
 threads s who<>Returned(inl value)->threads out who=Returned(inl value)->tick who s=Some(out,Read who value).
Proof.
 intro Run;destruct Run as[s out event Tick|s caller op out Different Call|s caller out event Different Tick];intros Fit Before Reply.
 - rewrite(completed s who out event value Fit Tick Reply)in Tick;exact Tick.
 - rewrite(SourceTypedRefThreadFrames.invoke_other V R s caller op out Call who Different)in Reply;contradiction.
 - rewrite(SourceTypedRefThreadFrames.tick_other V R s caller out event Tick who Different)in Reply;contradiction.
Qed.
Theorem origin who s out value:
 SourceTypedRefAwait.Runs V R(SourceTypedRefAwait.Get V R)who s out->
 SourceTypedRefAwait.Fits V R(SourceTypedRefAwait.Get V R)(threads s who)->
 threads s who<>Returned(inl value)->threads out who=Returned(inl value)->exists before after,
 SourceTypedRefAwait.Runs V R(SourceTypedRefAwait.Get V R)who s before /\
 tick who before=Some(after,Read who value) /\
 SourceTypedRefAwait.Runs V R(SourceTypedRefAwait.Get V R)who after out.
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH];intros Fit Before Reply;[contradiction|].
 pose proof(SourceTypedRefAwait.one V R(SourceTypedRefAwait.Get V R)who s mid First Fit)as MidFit.
 assert(Cases:(exists answer,threads mid who=Returned answer)\/(forall answer,threads mid who<>Returned answer)).
 {destruct(threads mid who);try(right;intros answer Impossible;discriminate);left;eexists;reflexivity. }
 destruct Cases as[[answer Middle]|NotReturned].
 - rewrite Middle in MidFit;destruct answer as[read|answer];[|contradiction].
   pose proof(SourceTypedRefAwait.returned_history V R(SourceTypedRefAwait.Get V R)who mid out(inl read)Rest Middle)as Same.
   rewrite Reply in Same;injection Same as Equal;subst read.
   exists s,mid;split;[constructor|split;[eapply produced;[exact First|exact Fit|exact Before|exact Middle]|exact Rest]].
 - destruct(IH MidFit(NotReturned(inl value))Reply)as[before[after[Prefix[Release Suffix]]]].
   exists before,after;split;[eapply SourceTypedRefAwait.more;[exact First|exact Prefix]|split;assumption].
Qed.
Theorem called who s start out value:
 SourceTypedRefHistory.invoke V R who SourceTypedRefHistory.Get s=Some start->
 SourceTypedRefAwait.Runs V R(SourceTypedRefAwait.Get V R)who start out->threads out who=Returned(inl value)->exists before after,
 SourceTypedRefAwait.Runs V R(SourceTypedRefAwait.Get V R)who start before /\
 tick who before=Some(after,Read who value) /\
 SourceTypedRefAwait.Runs V R(SourceTypedRefAwait.Get V R)who after out.
Proof.
 intros Call Run Reply;eapply origin;[exact Run|exact(SourceTypedRefAwait.invoked V R(SourceTypedRefAwait.Get V R)s who start Call)| |exact Reply].
 rewrite(SourceTypedRefThreadFrames.invoke_owner V R s who SourceTypedRefHistory.Get start Call);discriminate.
Qed.
End Values.
End SourceTypedRefReadOrigin.
Print Assumptions SourceTypedRefReadOrigin.origin.
Print Assumptions SourceTypedRefReadOrigin.called.
