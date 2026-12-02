(** A completed mark-at-push trace closes precisely the reachable set,
    using the local queue and processed-record invariant at each pop. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceHoistIndex SourceHoistNoteFold SourceHoistStackBounds SourceHoistKnowledge
 SourceHoistClosureReady SourceHoistReach SourceHoistTargetShape SourceHoistPushWalk SourceHoistPushInvariant.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistPushComplete.
Import SourceHoistKnowledge SourceHoistPushInvariant.
Theorem invariant lookup index dependencies target stack final:
 SourceHoistPushWalk.Run lookup index dependencies target stack final->forall before roots size,
 List.length target=size->SourceHoistIndex.Bounded size lookup->SourceHoistStackBounds.Marked target stack->NoDup stack->
 (forall position,Known before position->Known target position)->Fresh before stack->
 Closed before lookup index dependencies target stack->Sound before lookup index dependencies roots target->
 SourceHoistClosureReady.ClosedExcept before(Edges lookup index dependencies)final/\
 Sound before lookup index dependencies roots final/\(forall position,Known before position->Known final position).
Proof.
 intro Trace;induction Trace as[target|target rest current references final Members Trace IH];
 intros before roots size Length Bounded Marks Distinct Preserves FreshBefore Cover SoundBefore.
 - split.
   + intros position Marked;destruct(Cover position Marked)as[Old|[Empty|Processed]];[left;exact Old|contradiction|right;exact Processed].
   + split;[exact SoundBefore|exact Preserves].
 - assert(Current:Known target current)by(apply Marks;apply in_or_app;right;left;reflexivity).
   assert(RestMarks:SourceHoistStackBounds.Marked target rest).
   { intros position Member;apply Marks;apply in_or_app;left;exact Member. }
   assert(RestDistinct:NoDup rest)by(exact(NoDup_app_remove_r rest[current]Distinct)).
   destruct(SourceHoistNoteFold.notes_stack lookup index current references size Bounded target rest Length RestMarks RestDistinct)as[NextMarks NextDistinct].
   apply(IH before roots size).
   + rewrite SourceHoistNoteFold.notes_length;exact Length.
   + exact Bounded.
   + exact NextMarks.
   + exact NextDistinct.
   + intros position Old;apply(known_keeps target _ (SourceHoistTargetShape.notes_keeps lookup index current references target rest));exact(Preserves position Old).
   + exact(fresh_step before lookup index current references target rest Preserves FreshBefore).
   + exact(closed_step before lookup index dependencies current references target rest size Bounded Length Members Cover).
   + exact(sound_step before lookup index dependencies roots current references target rest size Bounded Length Members Current FreshBefore SoundBefore).
Qed.
Theorem exact_reach lookup index dependencies target stack final before roots size:
 SourceHoistPushWalk.Run lookup index dependencies target stack final->
 List.length target=size->SourceHoistIndex.Bounded size lookup->SourceHoistStackBounds.Marked target stack->NoDup stack->
 (forall position,Known before position->Known target position)->Fresh before stack->
 Closed before lookup index dependencies target stack->Sound before lookup index dependencies roots target->
 (forall position,In position roots->Known target position)->
 forall position,Known final position<->Known before position\/SourceHoistReach.Reach before(Edges lookup index dependencies)roots position.
Proof.
 intros Trace Length Bounded Marks Distinct Preserves FreshBefore Cover SoundBefore RootMarks.
 destruct(invariant lookup index dependencies target stack final Trace before roots size Length Bounded Marks Distinct Preserves FreshBefore Cover SoundBefore)
 as[Complete[FinalSound FinalPreserves]].
 assert(RootKnown:forall position,In position roots->Known final position).
 { intros position Member;apply(known_keeps target final(SourceHoistPushWalk.keeps lookup index dependencies target stack final Trace));exact(RootMarks position Member). }
 intros position;split;[apply FinalSound|intros[Old|Reached]].
 - exact(FinalPreserves position Old).
 - induction Reached as[point Member|point child Earlier IH NotOld Edge].
   + exact(RootKnown point Member).
   + destruct(Complete point IH)as[Old|Processed];[contradiction|exact(Processed child Edge)].
Qed.
End SourceHoistPushComplete.
Print Assumptions SourceHoistPushComplete.exact_reach.
