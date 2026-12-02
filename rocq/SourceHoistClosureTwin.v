(** The mark-at-push closure and mark-at-pop source walk produce identical
    target arrays, despite different edge order and duplicate references. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceHoistWalk SourceHoistIndex SourceHoistMarkLookup SourceHoistKnowledge SourceHoistTargetBounds
 SourceHoistClosureReady SourceHoistReach SourceHoistTargetShape SourceHoistPushWalk SourceHoistPushInvariant SourceHoistPushComplete
 SourceHoistNoteEdges SourceHoistStackBounds.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistClosureTwin.
Import SourceHoistKnowledge SourceHoistPushInvariant.
Lemma bounds lookup index dependencies size:
 SourceHoistIndex.Bounded size lookup->forall current,Forall(fun child=>child<size)(Edges lookup index dependencies current).
Proof.
 intros Bounded current;unfold Edges,SourceHoistNoteEdges.resolved;apply SourceHoistIndex.filter_forall,SourceHoistIndex.referenced_bound;exact Bounded.
Qed.
Theorem against_run lookup index dependencies before root sourceFinal pushFinal:
 SourceHoistIndex.Bounded(List.length before)lookup->SourceHoistTargetBounds.TargetBelow(S index)before->
 root<List.length before->nth_error before root=Some None->
 SourceHoistWalk.Run index(Edges lookup index dependencies)before[root]sourceFinal->
 SourceHoistPushWalk.Run lookup index dependencies(SourceHoistWalk.mark root index before)[root]pushFinal->sourceFinal=pushFinal.
Proof.
 intros Bounded Below Bound Empty Source Push.
 assert(FreshRoot:~Known before root)by(intros[value Read];rewrite Empty in Read;discriminate).
 assert(Preserves:forall position,Known before position->Known(SourceHoistWalk.mark root index before)position).
 { intros position Before;apply mark_keeps;exact Before. }
 assert(Marked:Known(SourceHoistWalk.mark root index before)root)by(apply mark_here;exact Bound).
 assert(Marks:SourceHoistStackBounds.Marked(SourceHoistWalk.mark root index before)[root]).
 { intros position[Same|Nothing];[subst position;exact Marked|contradiction]. }
 assert(Distinct:NoDup[root])by(constructor;[intro Nothing;contradiction|constructor]).
 assert(FreshBefore:Fresh before[root]).
 { intros position[Same|Nothing];[subst position;exact FreshRoot|contradiction]. }
 assert(Cover:Closed before lookup index dependencies(SourceHoistWalk.mark root index before)[root]).
 { intros position Mark;destruct(SourceHoistClosureReady.mark_cases before root index position Mark)as[Same|Old].
   - subst position;right;left;left;reflexivity.
   - left;exact Old. }
 assert(SoundBefore:Sound before lookup index dependencies[root](SourceHoistWalk.mark root index before)).
 { intros position Mark;destruct(SourceHoistClosureReady.mark_cases before root index position Mark)as[Same|Old].
   - subst position;right;apply SourceHoistReach.root;left;reflexivity.
   - left;exact Old. }
 assert(RootMarks:forall position,In position[root]->Known(SourceHoistWalk.mark root index before)position).
 { intros position[Same|Nothing];[subst position;exact Marked|contradiction]. }
 assert(PushReach:forall position,Known pushFinal position<->Known before position\/
 SourceHoistReach.Reach before(Edges lookup index dependencies)[root]position).
 { exact(SourceHoistPushComplete.exact_reach lookup index dependencies(SourceHoistWalk.mark root index before)[root]pushFinal before[root](List.length before)
 Push(SourceHoistWalk.mark_length before root index)Bounded Marks Distinct Preserves FreshBefore Cover SoundBefore RootMarks). }
 assert(SourceReach:forall position,Known sourceFinal position<->Known before position\/
 SourceHoistReach.Reach before(Edges lookup index dependencies)[root]position).
 { apply(SourceHoistReach.exact_reach index(Edges lookup index dependencies)before[root]sourceFinal);[exact Source|exact Below| |constructor;[exact Bound|constructor]].
   intros current Inside;exact(bounds lookup index dependencies(List.length before)Bounded current). }
 assert(InitialKeeps:SourceHoistTargetShape.Keeps before(SourceHoistWalk.mark root index before)).
 { intros position value Read;destruct(Nat.eq_dec position root)as[Same|Different].
   - subst position;rewrite Empty in Read;discriminate.
   - rewrite SourceHoistMarkLookup.mark_other by exact Different;exact Read. }
 apply(SourceHoistTargetShape.exact index before sourceFinal pushFinal).
 - exact(SourceHoistWalk.run_length _ _ _ _ _ Source).
 - rewrite(SourceHoistPushWalk.length _ _ _ _ _ _ Push),SourceHoistWalk.mark_length;reflexivity.
 - exact(SourceHoistTargetShape.run_keeps _ _ _ _ _ Source Below).
 - eapply SourceHoistTargetShape.keeps_trans;[exact InitialKeeps|exact(SourceHoistPushWalk.keeps _ _ _ _ _ _ Push)].
 - exact(SourceHoistTargetShape.run_labels _ _ _ _ _ Source).
 - eapply SourceHoistTargetShape.labels_trans;[apply SourceHoistTargetShape.mark_labels|exact(SourceHoistPushWalk.labels _ _ _ _ _ _ Push)].
 - intro position;rewrite SourceReach,PushReach;reflexivity.
Qed.
Theorem against_walk lookup index dependencies before root final degree:
 SourceHoistIndex.Bounded(List.length before)lookup->SourceHoistTargetBounds.TargetBelow(S index)before->
 root<List.length before->nth_error before root=Some None->
 (forall current,current<List.length before->List.length(Edges lookup index dependencies current)<=degree)->
 SourceHoistPushWalk.Run lookup index dependencies(SourceHoistWalk.mark root index before)[root]final->
 final=SourceHoistWalk.walk index degree(Edges lookup index dependencies)before[root].
Proof.
 intros Bounded Below Bound Empty Degree Push;symmetry;apply(against_run lookup index dependencies before root _ final Bounded Below Bound Empty);[|exact Push].
 apply SourceHoistWalk.complete with(size:=List.length before).
 - intros current Inside;split;[exact(bounds lookup index dependencies(List.length before)Bounded current)|exact(Degree current Inside)].
 - reflexivity.
 - constructor;[exact Bound|constructor].
Qed.
End SourceHoistClosureTwin.
Print Assumptions SourceHoistClosureTwin.against_walk.
