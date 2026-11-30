(** A pending atomic swap can finish after the actual current owner
    releases. It returns the value really exchanged, without a global
    quiescence premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefTickRuns SourceTypedRefGetProgress.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTypedRefAnySwapProgress.
Module P:=SourceTypedRefProtocol.
Module T:=SourceTypedRefTickRuns.
Section Values.
Context(V R:Type).
Theorem acquire(s:P.State V R)who replacement value:P.Good value s->P.threads s who=P.WaitingSwap replacement->exists events out actual,
 T.Runs V R s events out /\ length events<=2 /\ P.cell out=Some actual /\ P.threads out who=P.WaitingSwap replacement.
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
Theorem complete(s:P.State V R)who replacement value:P.Good value s->P.threads s who=P.WaitingSwap replacement->exists prefix out actual,
 T.Runs V R s(prefix++[(who,P.Swapped who actual replacement)])out /\ length prefix<=2 /\
 P.cell out=Some replacement /\ P.threads out who=P.Returned(inl actual).
Proof.
 intros Good Waiting;destruct(acquire s who replacement value Good Waiting)as[prefix[mid[actual[Run[Bound[Full Pending]]]]]].
 set(out:=P.mkState(Some replacement)(P.replace(P.threads mid)who(P.Returned(inl actual)))).
 assert(Tick:P.tick who mid=Some(out,P.Swapped who actual replacement))by(unfold P.tick;rewrite Pending,Full;reflexivity).
 exists prefix,out,actual;split;[eapply T.append;[exact Run|eapply T.more;[exact Tick|constructor]]|split;[exact Bound|split;[reflexivity|]]].
 unfold out;cbn[P.threads];apply P.same.
Qed.
End Values.
End SourceTypedRefAnySwapProgress.
Print Assumptions SourceTypedRefAnySwapProgress.complete.
