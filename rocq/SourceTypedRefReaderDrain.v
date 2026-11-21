(** A sole waiting writer can drain an in-flight reader with only read
    events. The prefix preserves the writer's pending callback and leaves
    the original cell value available for its two actual modify ticks. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefSingleWriter
 SourceTypedRefTickRuns SourceTypedRefThreadFrames.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTypedRefReaderDrain.
Section Values.
Context(V R:Type).
Definition ReadOnly(event:SourceTypedRefProtocol.Event V R):Prop:=
 match event with SourceTypedRefProtocol.Silent|SourceTypedRefProtocol.Read _ _=>True|_=>False end.
Definition ReadEvents events:=Forall(fun entry:nat*SourceTypedRefProtocol.Event V R=>ReadOnly(snd entry))events.
Theorem reader s owner value copied:
 SourceTypedRefProtocol.threads s owner=SourceTypedRefProtocol.HeldGet value copied->exists events out,
 SourceTypedRefTickRuns.Runs V R s events out /\ ReadEvents events /\ length events<=2 /\
 SourceTypedRefProtocol.cell out=Some value /\
 forall who,who<>owner->SourceTypedRefProtocol.threads out who=SourceTypedRefProtocol.threads s who.
Proof.
 intro Held;destruct copied.
 - destruct(SourceTypedRefTickRuns.release_get V R s owner value Held)as[out[Tick[Cell[Reply Frame]]]].
   exists[(owner,SourceTypedRefProtocol.Read owner value)],out;split;[eapply SourceTypedRefTickRuns.more;[exact Tick|constructor]|split;[repeat constructor|split;[cbn;lia|split;assumption]]].
 - set(mid:=SourceTypedRefProtocol.update s owner(SourceTypedRefProtocol.HeldGet value true)).
   assert(First:SourceTypedRefProtocol.tick owner s=Some(mid,SourceTypedRefProtocol.Silent))by(unfold SourceTypedRefProtocol.tick;rewrite Held;reflexivity).
   assert(Middle:SourceTypedRefProtocol.threads mid owner=SourceTypedRefProtocol.HeldGet value true).
   { unfold mid,SourceTypedRefProtocol.update;cbn[SourceTypedRefProtocol.threads];apply SourceTypedRefProtocol.same. }
   destruct(SourceTypedRefTickRuns.release_get V R mid owner value Middle)as[out[Second[Cell[Reply Frame]]]].
   exists[(owner,SourceTypedRefProtocol.Silent);(owner,SourceTypedRefProtocol.Read owner value)],out.
   split;[eapply SourceTypedRefTickRuns.more;[exact First|eapply SourceTypedRefTickRuns.more;[exact Second|constructor]]|split;[repeat constructor|split;[cbn;lia|split;[exact Cell|]]]].
   intros who Different;rewrite Frame by exact Different;exact(SourceTypedRefThreadFrames.tick_other V R s owner mid SourceTypedRefProtocol.Silent First who Different).
Qed.
Theorem drain s who f value:
 SourceTypedRefProtocol.Good value s->SourceTypedRefSingleWriter.Safe V R(Some(who,f))s->
 SourceTypedRefProtocol.threads s who=SourceTypedRefProtocol.WaitingModify f->exists events out,
 SourceTypedRefTickRuns.Runs V R s events out /\ ReadEvents events /\ length events<=2 /\
 SourceTypedRefProtocol.cell out=Some value /\ SourceTypedRefProtocol.threads out who=SourceTypedRefProtocol.WaitingModify f.
Proof.
 intros Good Safe Waiting;unfold SourceTypedRefProtocol.Good in Good;destruct(SourceTypedRefProtocol.cell s)as[stored|]eqn:Cell.
 - destruct Good as[Equal _];subst stored;exists[],s;split;[constructor|split;[constructor|split;[cbn;lia|split;assumption]]].
 - destruct Good as[owner[Own Others]];pose proof(Safe owner)as Permit.
   destruct(SourceTypedRefProtocol.threads s owner)as[| |g|held copied|g held|answer|next]eqn:At;cbn[SourceTypedRefProtocol.owned]in Own;try discriminate.
   + injection Own as Value;subst held.
     assert(Different:who<>owner)by(intro Equal;subst owner;rewrite Waiting in At;discriminate).
     destruct(reader s owner value copied At)as[events[out[Run[Pure[Bound[Full Frame]]]]]].
     exists events,out;split;[exact Run|split;[exact Pure|split;[exact Bound|split;[exact Full|rewrite Frame by exact Different;exact Waiting]]]].
   + cbn[SourceTypedRefSingleWriter.SafePhase]in Permit;injection Permit as Owner Callback;subst owner;rewrite Waiting in At;discriminate.
Qed.
End Values.
End SourceTypedRefReaderDrain.
Print Assumptions SourceTypedRefReaderDrain.drain.
