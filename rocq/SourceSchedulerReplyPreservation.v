(** A reply mailbox refers to an actual returned counter value and a
    unique modify-release index. Delivery consumes that index exactly once. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceSchedulerReplyMailbox SourceSchedulerBlockOwnership
 SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefThreadFrames.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerReplyPreservation.
Import SourceSchedulerReplyMailbox.
Lemma reset_subset blocks owner:forall who key,
 SourceSchedulerBlockOwnership.inside(SourceSchedulerBlockOwnership.replace blocks owner(0,0)who)key->
 SourceSchedulerBlockOwnership.inside(blocks who)key.
Proof.
 intros who key At;destruct(Nat.eq_dec who owner)as[->|Different].
 - rewrite SourceSchedulerBlockOwnership.same in At;unfold SourceSchedulerBlockOwnership.inside in At;cbn in At;lia.
 - rewrite SourceSchedulerBlockOwnership.read_other in At by exact Different;exact At.
Qed.
Theorem invoked s owner modify raw:Valid s->
 SourceTypedRefHistory.invoke nat nat owner(request modify)(reference s)=Some raw->Valid(called s raw owner).
Proof.
 intros[Own Aligned]Run;split.
 - cbn[called answers delivered slots];eapply SourceSchedulerBlockOwnership.shrunk;[exact Own|apply reset_subset].
 - intros who key At;cbn[called slots]in At;cbn[called reference answers].
   destruct(Nat.eq_dec who owner)as[->|Different].
   + rewrite SourceSchedulerBlockOwnership.same in At;unfold SourceSchedulerBlockOwnership.inside in At;cbn in At;lia.
   + rewrite SourceSchedulerBlockOwnership.read_other in At by exact Different;destruct(Aligned who key At)as[value[Returned Read]].
     exists value;rewrite(SourceTypedRefThreadFrames.invoke_other nat nat _ _ _ _ Run who Different);split;assumption.
Qed.
Lemma pending_cannot_tick s owner raw event:Aligned s->SourceTypedRefProtocol.tick owner(reference s)=Some(raw,event)->
 forall key,~SourceSchedulerBlockOwnership.inside(slots s owner)key.
Proof.
 intros Aligned Run key At;destruct(Aligned owner key At)as[value[Returned Read]].
 rewrite(SourceTypedRefThreadFrames.returned nat nat _ _ _ Returned)in Run;discriminate.
Qed.
Lemma framed s owner raw event:Aligned s->SourceTypedRefProtocol.tick owner(reference s)=Some(raw,event)->
 Aligned(mkState raw(slots s)(answers s)(delivered s)).
Proof.
 intros Before Run who key At;cbn[slots]in At;cbn[reference answers].
 destruct(Nat.eq_dec who owner)as[->|Different].
 - exfalso;exact(pending_cannot_tick s owner raw event Before Run key At).
 - destruct(Before who key At)as[value[Returned Read]];exists value.
   rewrite(SourceTypedRefThreadFrames.tick_other nat nat _ _ _ _ Run who Different);split;assumption.
Qed.
Theorem advanced s owner raw event:Valid s->SourceTypedRefProtocol.tick owner(reference s)=Some(raw,event)->
 Valid(observed s raw event).
Proof.
 intros[Own Before]Run;destruct event as[|who value|who old value next|who old next];
 try(split;[exact Own|eapply framed;[exact Before|exact Run]]).
 destruct(SourceTypedRefThreadFrames.modify_reply nat nat _ _ _ _ _ _ _ Run)as[Who Returned];subst who.
 split.
 - cbn[observed answers delivered slots];rewrite length_app;cbn[length];replace(length(answers s)+1)with(S(length(answers s)))by lia.
   apply SourceSchedulerBlockOwnership.allocated;[exact Own|lia].
 - intros who key At;cbn[observed slots]in At;cbn[observed reference answers].
   destruct(Nat.eq_dec who owner)as[->|Different].
   + rewrite SourceSchedulerBlockOwnership.same in At;unfold SourceSchedulerBlockOwnership.inside in At;cbn in At.
     assert(Key:key=length(answers s))by lia;subst key;exists value;split;[exact Returned|].
     rewrite nth_error_app2 by lia;rewrite Nat.sub_diag;reflexivity.
   + rewrite SourceSchedulerBlockOwnership.read_other in At by exact Different;destruct(Before who key At)as[answer[Reply Read]].
     exists answer;split.
     * rewrite(SourceTypedRefThreadFrames.tick_other nat nat _ _ _ _ Run who Different);exact Reply.
     * destruct Own as[_[_ Active]];destruct(Active who key At)as[Bound _];rewrite nth_error_app1 by exact Bound;exact Read.
Qed.
Lemma consume_subset blocks owner lo hi:blocks owner=(lo,hi)->forall who key,
 SourceSchedulerBlockOwnership.inside(SourceSchedulerBlockOwnership.replace blocks owner(S lo,hi)who)key->
 SourceSchedulerBlockOwnership.inside(blocks who)key.
Proof.
 intros At who key There;destruct(Nat.eq_dec who owner)as[->|Different].
 - rewrite SourceSchedulerBlockOwnership.same in There;rewrite At;unfold SourceSchedulerBlockOwnership.inside in *;cbn in *;lia.
 - rewrite SourceSchedulerBlockOwnership.read_other in There by exact Different;exact There.
Qed.
Theorem taken s owner out key ready:Valid s->take owner s=Some(out,(key,ready))->
 Valid out /\ nth_error(answers s)key=Some ready /\ delivered out=key::delivered s /\ ~In key(delivered s).
Proof.
 intros[Own Before]Run;unfold take in Run;destruct(slots s owner)as[lo hi]eqn:At.
 destruct(lo<?hi)eqn:Test;[apply Nat.ltb_lt in Test|discriminate].
 destruct(SourceTypedRefProtocol.threads(reference s)owner)as[| |f|v copied|f v|reply|value]eqn:Phase;try discriminate.
 destruct reply as[read|answer];[discriminate|].
 injection Run as Out Key Ready;subst out key ready.
 assert(Inside:SourceSchedulerBlockOwnership.inside(slots s owner)lo)by(rewrite At;unfold SourceSchedulerBlockOwnership.inside;cbn;lia).
 destruct(Before owner lo Inside)as[value[Returned Read]];rewrite Phase in Returned;injection Returned as Value;subst value.
 split.
 - split.
   + cbn[answers delivered slots];eapply SourceSchedulerBlockOwnership.advanced;[exact Own|exact At|exact Test].
   + intros who key There;cbn[slots]in There;cbn[reference answers];apply Before.
     eapply consume_subset;[exact At|exact There].
 - split;[exact Read|split;[reflexivity|destruct Own as[_[_ Active]];exact(proj1(proj2(Active owner lo Inside))) ]].
Qed.
End SourceSchedulerReplyPreservation.
Print Assumptions SourceSchedulerReplyPreservation.advanced.
Print Assumptions SourceSchedulerReplyPreservation.taken.
