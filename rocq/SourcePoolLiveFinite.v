(** A concrete finite report read schedule, without concurrent writes.
    Arbitrary write/read interleavings remain covered by run_summary; this
    construction establishes that the report is not a vacuous endpoint. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourcePoolLive SourcePoolLiveFacts.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolLiveFinite.
Import SourcePoolLive.
Module F:=SourcePoolLiveFacts.
Definition measure live cursor:=2*(length(current live)-index cursor)+match pending cursor with None=>1|Some _=>0 end.
Theorem decreases now live cursor next event reading:F.Valid live cursor->
 read now live cursor=Some(next,event,reading)->measure live next<measure live cursor.
Proof.
 intros[Bound Active]Run;unfold read in Run;unfold measure;destruct(pending cursor)as[c|]eqn:Pending.
 - destruct(Active c eq_refl)as[Positive Inside];inversion Run;subst next;cbn[index pending];lia.
 - destruct(nth_error(current live)(index cursor))as[c|]eqn:At;[|discriminate].
   assert(Inside:index cursor<length(current live))by(apply nth_error_Some;rewrite At;discriminate).
   destruct(0<?c);inversion Run;subst next;cbn[index pending];lia.
Qed.
Fixpoint drive fuel now live cursor:=match fuel with
 |0=>cursor|S fuel=>match read now live cursor with
   |None=>cursor|Some(next,_,_)=>drive fuel now live next end end.
Theorem trace fuel now live:forall cursor,exists events readings,
 Runs now live cursor events readings live(drive fuel now live cursor).
Proof.
 induction fuel;intro cursor;[exists[],[];constructor|cbn[drive]].
 destruct(read now live cursor)as[[[next event]reading]|]eqn:Read.
 - destruct(IHfuel next)as[events[readings Trace]].
   exists(event::events),(observed reading++readings);eapply more with(action:=SourcePoolLive.Read).
   + cbn[step];rewrite Read;reflexivity.
   + exact Trace.
 - exists[],[];constructor.
Qed.
Theorem complete fuel now live:forall cursor,F.Valid live cursor->measure live cursor<=fuel->
 finished live(drive fuel now live cursor)=true.
Proof.
 induction fuel;intros cursor Good Bound;cbn[drive].
 - destruct(read now live cursor)as[[[next event]reading]|]eqn:Read.
   + pose proof(decreases _ _ _ _ _ _ Good Read);lia.
   + apply F.read_none with(now:=now);exact Read.
 - destruct(read now live cursor)as[[[next event]reading]|]eqn:Read.
   + apply IHfuel;[exact(F.read_valid _ _ _ _ _ _ Good Read)|].
     pose proof(decreases _ _ _ _ _ _ Good Read);lia.
   + apply F.read_none with(now:=now);exact Read.
Qed.
Definition execute now live:=drive(measure live reader)now live reader.
Theorem execution now live:exists events readings,
 Runs now live reader events readings live(execute now live) /\
 finished live(execute now live)=true /\ seen(execute now live)=summary readings.
Proof.
 destruct(trace(measure live reader)now live reader)as[events[readings Trace]].
 exists events,readings;split;[exact Trace|split].
 - apply complete;[apply F.initial|reflexivity].
 - exact(F.run_summary _ _ _ _ _ _ _ Trace).
Qed.
End SourcePoolLiveFinite.
Print Assumptions SourcePoolLiveFinite.execution.
