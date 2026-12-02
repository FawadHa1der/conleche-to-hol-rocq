(** Processing one popped record retains closure, reachability and the
    queue invariant for the exact mark-at-push source note fold. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceHoistIndex SourceHoistNoteFold SourceHoistKnowledge
 SourceHoistNoteKnowledge SourceHoistNoteEdges SourceHoistNoteQueue SourceHoistTargetShape SourceHoistReach.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistPushInvariant.
Import SourceHoistKnowledge.
Definition Edges lookup index(dependencies:nat->list Name)current:=
 SourceHoistNoteEdges.resolved lookup index current(dependencies current).
Definition Fresh before stack:=forall position,In position stack->~Known before position.
Definition Closed before lookup index dependencies target stack:=forall position,Known target position->
 Known before position\/In position stack\/forall child,In child(Edges lookup index dependencies position)->Known target child.
Definition Sound before lookup index dependencies roots target:=forall position,Known target position->
 Known before position\/SourceHoistReach.Reach before(Edges lookup index dependencies)roots position.
Lemma known_keeps before after:SourceHoistTargetShape.Keeps before after->
 forall position,Known before position->Known after position.
Proof. intros Keeps position[value Read];exists value;exact(Keeps position value Read). Qed.
Lemma reference_edges lookup index dependencies current references:
 (forall name,In name references<->In name(dependencies current))->forall position,
 SourceHoistNoteKnowledge.Introduced lookup index current references position<->In position(Edges lookup index dependencies current).
Proof.
 intros Members position;unfold Edges;rewrite SourceHoistNoteEdges.resolved_members.
 apply SourceHoistNoteEdges.introduced_same;exact Members.
Qed.
Theorem fresh_step before lookup index current references target rest:
 (forall position,Known before position->Known target position)->Fresh before(rest++[current])->
 Fresh before(snd(SourceHoistNoteFold.notes lookup index current references target rest)).
Proof.
 intros Preserves FreshBefore position Member Old.
 pose proof(SourceHoistNoteQueue.old lookup index current references target rest position(Preserves position Old)Member)as Pending.
 apply(FreshBefore position);[apply in_or_app;left;exact Pending|exact Old].
Qed.
Theorem closed_step before lookup index dependencies current references target rest size:
 SourceHoistIndex.Bounded size lookup->List.length target=size->
 (forall name,In name references<->In name(dependencies current))->
 Closed before lookup index dependencies target(rest++[current])->
 Closed before lookup index dependencies
 (fst(SourceHoistNoteFold.notes lookup index current references target rest))
 (snd(SourceHoistNoteFold.notes lookup index current references target rest)).
Proof.
 intros Bounded Length Members Cover position Marked.
 destruct(SourceHoistNoteQueue.newly_marked lookup index current references target rest position Marked)as[OldMarked|Queued].
 - destruct(Cover position OldMarked)as[Old|[Pending|Processed]].
   + left;exact Old.
   + apply in_app_or in Pending;destruct Pending as[Remaining|[Same|Empty]].
     * right;left;apply SourceHoistNoteQueue.keeps;exact Remaining.
     * subst position;right;right;intros child Edge.
       apply(proj2(SourceHoistNoteKnowledge.notes lookup index current references size Bounded target rest Length child)).
       right;apply(proj2(reference_edges lookup index dependencies current references Members child));exact Edge.
     * contradiction.
   + right;right;intros child Edge;apply(known_keeps target _ (SourceHoistTargetShape.notes_keeps lookup index current references target rest)).
     exact(Processed child Edge).
 - right;left;exact Queued.
Qed.
Theorem sound_step before lookup index dependencies roots current references target rest size:
 SourceHoistIndex.Bounded size lookup->List.length target=size->
 (forall name,In name references<->In name(dependencies current))->
 Known target current->Fresh before(rest++[current])->Sound before lookup index dependencies roots target->
 Sound before lookup index dependencies roots(fst(SourceHoistNoteFold.notes lookup index current references target rest)).
Proof.
 intros Bounded Length Members Current FreshBefore SoundBefore.
 assert(NotOld:~Known before current)by(apply FreshBefore;apply in_or_app;right;left;reflexivity).
 assert(CurrentReach:SourceHoistReach.Reach before(Edges lookup index dependencies)roots current).
 { destruct(SoundBefore current Current)as[Old|Reached];[contradiction|exact Reached]. }
 intros position Marked;destruct(proj1(SourceHoistNoteKnowledge.notes lookup index current references size Bounded target rest Length position)Marked)as[Old|New].
 - exact(SoundBefore position Old).
 - right;eapply SourceHoistReach.next;[exact CurrentReach|exact NotOld|].
   apply(proj1(reference_edges lookup index dependencies current references Members position));exact New.
Qed.
End SourceHoistPushInvariant.
Print Assumptions SourceHoistPushInvariant.closed_step.
Print Assumptions SourceHoistPushInvariant.sound_step.
