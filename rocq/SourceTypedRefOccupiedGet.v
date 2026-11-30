(** A fresh get on an occupied reference has a concrete three-tick path
    returning its exact current value and preserving every other caller.
    Pending operations need not be absent; they are not scheduled here. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefGetCall SourceTypedRefTickRuns.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTypedRefOccupiedGet.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Section Values.
Context(V R:Type).
Theorem complete who s value:P.Good value s->P.cell s=Some value->SourceTypedRefGetCall.Available V R who s->exists events out,
 SourceTypedRefGetCall.Call V R who s events out value /\ length events<=3 /\ P.Good value out /\ P.cell out=Some value /\
 SourceTypedRefGetCall.Available V R who out /\ forall other,other<>who->P.threads out other=P.threads s other.
Proof.
 intros Good Cell Available.
 set(start:=P.update s who P.WaitingGet).
 assert(Invoke:H.invoke V R who H.Get s=Some start).
 { unfold H.invoke;destruct Available as[Idle|[answer Returned]];rewrite Idle||rewrite Returned;reflexivity. }
 set(held:=P.mkState None(P.replace(P.threads start)who(P.HeldGet value false))).
 assert(First:P.tick who start=Some(held,P.Silent)).
 { unfold P.tick,start,P.update;cbn[P.threads P.cell];rewrite P.same,Cell;reflexivity. }
 assert(Held:P.threads held who=P.HeldGet value false)by(unfold held;cbn[P.threads];apply P.same).
 destruct(SourceTypedRefTickRuns.reader V R held who value false Held)as(events & out & Rest & Bound & Full & Reply & Others).
 assert(Frame:forall other,other<>who->P.threads out other=P.threads s other).
 { intros other Different;rewrite Others by exact Different;unfold held,start,P.update;cbn[P.threads];rewrite !P.other by exact Different;reflexivity. }
 exists((who,P.Silent)::events),out;split.
 - exists start;split;[exact Invoke|split;[eapply SourceTypedRefTickRuns.more;[exact First|exact Rest]|exact Reply]].
 - split;[cbn[length];lia|split].
   + unfold P.Good;rewrite Full;split;[reflexivity|intro other].
     destruct(Nat.eq_dec other who)as[->|Different].
     * rewrite Reply;reflexivity.
     * rewrite Frame by exact Different;unfold P.Good in Good;rewrite Cell in Good;exact(proj2 Good other).
   + split;[exact Full|split;[right;exists(inl value);exact Reply|exact Frame]].
Qed.
End Values.
End SourceTypedRefOccupiedGet.
Print Assumptions SourceTypedRefOccupiedGet.complete.
