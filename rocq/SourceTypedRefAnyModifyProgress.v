(** A pending modifyGet can finish from every good reference state.
    The current owner, if any, first releases its real read or modify;
    the new callback uses the value actually acquired afterwards. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefTickRuns SourceTypedRefGetProgress SourceTypedRefModifyProgress.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTypedRefAnyModifyProgress.
Module P:=SourceTypedRefProtocol.
Module T:=SourceTypedRefTickRuns.
Section Values.
Context(V R:Type).
Theorem acquire(s:P.State V R)who f value:P.Good value s->P.threads s who=P.WaitingModify f->exists events out actual,
 T.Runs V R s events out /\ length events<=2 /\ P.cell out=Some actual /\ P.threads out who=P.WaitingModify f.
Proof.
 intros Good Waiting;unfold P.Good in Good;destruct(P.cell s)as[stored|]eqn:Cell.
 - exists[],s,stored;split;[constructor|split;[cbn;lia|split;assumption]].
 - destruct Good as[owner[Own Others]].
   destruct(P.threads s owner)as[| |g|held copied|g held|answer|next]eqn:At;cbn[P.owned]in Own;try discriminate.
   + injection Own as Equal;subst held.
     assert(Different:who<>owner)by(intro Equal;subst owner;rewrite Waiting in At;discriminate).
     destruct(T.reader V R s owner value copied At)as[events[out[Run[Bound[Full[Reply Frame]]]]]].
     exists events,out,value;split;[exact Run|split;[exact Bound|split;[exact Full|rewrite Frame by exact Different;exact Waiting]]].
   + injection Own as Equal;subst held.
     assert(Different:who<>owner)by(intro Equal;subst owner;rewrite Waiting in At;discriminate).
     destruct(SourceTypedRefGetProgress.release_modify V R s owner g value At)as[out[Tick[Full Frame]]].
     exists[(owner,P.Modify owner value(fst(g value))(snd(g value)))],out,(snd(g value)).
     split;[eapply T.more;[exact Tick|constructor]|split;[cbn;lia|split;[exact Full|rewrite Frame by exact Different;exact Waiting]]].
Qed.
Theorem complete(s:P.State V R)who f value:P.Good value s->P.threads s who=P.WaitingModify f->exists prefix out actual,
 T.Runs V R s(prefix++[(who,P.Silent);(who,P.Modify who actual(fst(f actual))(snd(f actual)))])out /\
 length prefix<=2 /\ P.threads out who=P.Returned(inr(fst(f actual))).
Proof.
 intros Good Waiting;destruct(acquire s who f value Good Waiting)as[prefix[mid[actual[Run[Bound[Full Pending]]]]]].
 destruct(SourceTypedRefModifyProgress.ticks V R mid who f actual Full Pending)as[held[out[Take[Release Reply]]]].
 exists prefix,out,actual;split.
 - eapply T.append;[exact Run|eapply T.more;[exact Take|eapply T.more;[exact Release|constructor]]].
 - split;assumption.
Qed.
End Values.
End SourceTypedRefAnyModifyProgress.
Print Assumptions SourceTypedRefAnyModifyProgress.complete.
