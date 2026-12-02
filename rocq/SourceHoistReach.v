(** The source walk marks exactly the nodes reached before an already
    marked boundary. Edge order and duplicate occurrences are immaterial. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceHoistWalk SourceHoistTargetBounds SourceHoistKnowledge SourceHoistClosureReady.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistReach.
Import SourceHoistKnowledge SourceHoistClosureReady.
Inductive Reach before(edges:nat->list nat)(roots:list nat):nat->Prop:=
 | root:forall position,In position roots->Reach before edges roots position
 | next:forall position child,Reach before edges roots position->~Known before position->
     In child(edges position)->Reach before edges roots child.
Definition Sound before edges roots target:=forall position,Known target position->
 Known before position\/Reach before edges roots position.
Theorem run_sound before roots index edges target stack final:
 SourceHoistWalk.Run index edges target stack final->
 SourceHoistTargetBounds.TargetBelow(S index)target->
 (forall position,Known before position->Known target position)->
 Sound before edges roots target->Forall(Reach before edges roots)stack->
 Sound before edges roots final.
Proof.
 intro Run;induction Run;intros Below Preserves Prior Stack;[exact Prior| |].
 - inversion Stack as[|head tail Head Tail];subst head tail.
   apply IHRun;assumption.
 - inversion Stack as[|head tail Head Tail];subst head tail.
   assert(New:~Known before k).
   { intro Old;pose proof(proj2(pending_false index target k Below)(Preserves k Old))as False;congruence. }
   apply IHRun.
   + apply SourceHoistTargetBounds.mark;[exact Below|lia].
   + intros position Old;apply mark_keeps;exact(Preserves position Old).
   + intros position Marked;destruct(mark_cases target k index position Marked)as[Same|Already].
     * subst position;right;exact Head.
     * exact(Prior position Already).
   + apply Forall_app;split;[apply Forall_rev;apply Forall_forall;intros child Edge;eapply next;[exact Head|exact New|exact Edge]|exact Tail].
Qed.
Theorem exact_reach index edges before roots final:
 SourceHoistWalk.Run index edges before roots final->
 SourceHoistTargetBounds.TargetBelow(S index)before->
 (forall position,position<List.length before->Forall(fun child=>child<List.length before)(edges position))->
 Forall(fun position=>position<List.length before)roots->
 forall position,Known final position<->Known before position\/Reach before edges roots position.
Proof.
 intros Run Below Bounds Roots.
 assert(Cover:Covers before edges before roots)by(intros position Marked;left;exact Marked).
 assert(Account:forall position,In position roots->Accounts before roots position)by(intros position Member;right;exact Member).
 destruct(exhausted before roots index edges before roots final Run(List.length before)Below eq_refl Bounds Roots Cover Account)as[Closed RootKnown].
 assert(SoundFinal:Sound before edges roots final).
 { apply(run_sound before roots index edges before roots final Run Below).
   - intros position Marked;exact Marked.
   - intros position Marked;left;exact Marked.
   - apply Forall_forall;intros position Member;apply root;exact Member. }
 intros position;split;[apply SoundFinal|intros[Old|Reached]].
 - exact(run_keeps index edges before roots final Run position Old).
 - induction Reached as[point Member|point child Earlier IH NotOld Edge].
   + apply RootKnown;exact Member.
   + destruct(Closed point IH)as[Old|Children];[contradiction|apply Children;exact Edge].
Qed.
End SourceHoistReach.
Print Assumptions SourceHoistReach.exact_reach.
