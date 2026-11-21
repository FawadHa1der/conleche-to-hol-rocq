(** A resumed modify reply comes from the exact pending callback at its
    actual release. The old value, new value and reply are linked by that
    callback, even when caller resumption is delayed by other threads. *)
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefThreadFrames SourceTypedRefAwait.
Unset Implicit Arguments.
Module SourceTypedRefModifyOrigin.
Import SourceTypedRefProtocol.
Section Values.
Context(V R:Type).
Lemma completed(f:V->R*V)(s:State V R)who out event answer:
 SourceTypedRefAwait.Fits V R(SourceTypedRefAwait.Modify V R f)(threads s who)->
 tick who s=Some(out,event)->threads out who=Returned(inr answer)->exists old,
 event=Modify who old answer(snd(f old)) /\ fst(f old)=answer.
Proof.
 intros Fit Tick Reply;unfold tick in Tick;destruct(threads s who)as[| |g|held copied|g held|reply|next]eqn:Phase;
 try discriminate;try contradiction.
 - destruct(cell s);injection Tick as Out Event;subst out event.
   + cbn[threads]in Reply;rewrite same in Reply;discriminate.
   + rewrite Phase in Reply;discriminate.
 - change(g=f)in Fit;subst g;injection Tick as Out Event;subst out event.
   cbn[threads]in Reply;rewrite same in Reply;injection Reply as Equal.
   exists held;split;[rewrite Equal;reflexivity|exact Equal].
Qed.
Lemma produced f s who out answer:
 SourceTypedRefAwait.Step V R(SourceTypedRefAwait.Modify V R f)who s out->
 SourceTypedRefAwait.Fits V R(SourceTypedRefAwait.Modify V R f)(threads s who)->
 threads s who<>Returned(inr answer)->threads out who=Returned(inr answer)->exists old,
 tick who s=Some(out,Modify who old answer(snd(f old))) /\ fst(f old)=answer.
Proof.
 intro Run;destruct Run as[s out event Tick|s caller op out Different Call|s caller out event Different Tick];intros Fit Before Reply.
 - destruct(completed f s who out event answer Fit Tick Reply)as[old[Event Result]];rewrite Event in Tick;exists old;split;assumption.
 - rewrite(SourceTypedRefThreadFrames.invoke_other V R s caller op out Call who Different)in Reply;contradiction.
 - rewrite(SourceTypedRefThreadFrames.tick_other V R s caller out event Tick who Different)in Reply;contradiction.
Qed.
Theorem origin f who s out answer:
 SourceTypedRefAwait.Runs V R(SourceTypedRefAwait.Modify V R f)who s out->
 SourceTypedRefAwait.Fits V R(SourceTypedRefAwait.Modify V R f)(threads s who)->
 threads s who<>Returned(inr answer)->threads out who=Returned(inr answer)->exists before after old,
 SourceTypedRefAwait.Runs V R(SourceTypedRefAwait.Modify V R f)who s before /\
 tick who before=Some(after,Modify who old answer(snd(f old))) /\ fst(f old)=answer /\
 SourceTypedRefAwait.Runs V R(SourceTypedRefAwait.Modify V R f)who after out.
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH];intros Fit Before Reply;[contradiction|].
 pose proof(SourceTypedRefAwait.one V R(SourceTypedRefAwait.Modify V R f)who s mid First Fit)as MidFit.
 assert(Cases:(exists result,threads mid who=Returned result)\/(forall result,threads mid who<>Returned result)).
 {destruct(threads mid who);try(right;intros result Impossible;discriminate);left;eexists;reflexivity. }
 destruct Cases as[[result Middle]|NotReturned].
 - rewrite Middle in MidFit;destruct result as[read|result];[contradiction|].
   pose proof(SourceTypedRefAwait.returned_history V R(SourceTypedRefAwait.Modify V R f)who mid out(inr result)Rest Middle)as Same.
   rewrite Reply in Same;injection Same as Equal;subst result.
   destruct(produced f s who mid answer First Fit Before Middle)as[old[Tick Result]].
   exists s,mid,old;split;[constructor|split;[exact Tick|split;assumption]].
 - destruct(IH MidFit(NotReturned(inr answer))Reply)as[before[after[old[Prefix[Release[Result Suffix]]]]]].
   exists before,after,old;split;[eapply SourceTypedRefAwait.more;[exact First|exact Prefix]|split;[exact Release|split;assumption]].
Qed.
Theorem called f who s start out answer:
 SourceTypedRefHistory.invoke V R who(SourceTypedRefHistory.ModifyGet f)s=Some start->
 SourceTypedRefAwait.Runs V R(SourceTypedRefAwait.Modify V R f)who start out->threads out who=Returned(inr answer)->exists before after old,
 SourceTypedRefAwait.Runs V R(SourceTypedRefAwait.Modify V R f)who start before /\
 tick who before=Some(after,Modify who old answer(snd(f old))) /\ fst(f old)=answer /\
 SourceTypedRefAwait.Runs V R(SourceTypedRefAwait.Modify V R f)who after out.
Proof.
 intros Call Run Reply;eapply origin;[exact Run|exact(SourceTypedRefAwait.invoked V R(SourceTypedRefAwait.Modify V R f)s who start Call)| |exact Reply].
 rewrite(SourceTypedRefThreadFrames.invoke_owner V R s who(SourceTypedRefHistory.ModifyGet f)start Call);discriminate.
Qed.
End Values.
End SourceTypedRefModifyOrigin.
Print Assumptions SourceTypedRefModifyOrigin.called.
