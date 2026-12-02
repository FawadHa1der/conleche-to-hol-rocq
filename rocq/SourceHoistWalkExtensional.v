(** Complete source walks depend on edge membership. Repeated references and
    their traversal order cannot alter the final target values. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceHoistWalk SourceHoistTargetBounds SourceHoistKnowledge SourceHoistReach SourceHoistTargetShape.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistWalkExtensional.
Theorem reach before left right roots:
 (forall parent child,In child(left parent)<->In child(right parent))->
 forall position,SourceHoistReach.Reach before left roots position<->SourceHoistReach.Reach before right roots position.
Proof.
 intros Same position;split;intro Reached;induction Reached.
 - apply SourceHoistReach.root;assumption.
 - eapply SourceHoistReach.next;[exact IHReached|assumption|apply Same;assumption].
 - apply SourceHoistReach.root;assumption.
 - eapply SourceHoistReach.next;[exact IHReached|assumption|apply Same;assumption].
Qed.
Theorem runs index left right before roots leftFinal rightFinal:
 (forall parent child,In child(left parent)<->In child(right parent))->
 SourceHoistTargetBounds.TargetBelow(S index)before->
 (forall parent,parent<List.length before->Forall(fun child=>child<List.length before)(left parent))->
 (forall parent,parent<List.length before->Forall(fun child=>child<List.length before)(right parent))->
 Forall(fun position=>position<List.length before)roots->
 SourceHoistWalk.Run index left before roots leftFinal->SourceHoistWalk.Run index right before roots rightFinal->
 leftFinal=rightFinal.
Proof.
 intros Same Below LeftBounds RightBounds Roots Left Right.
 apply(SourceHoistTargetShape.exact index before leftFinal rightFinal).
 - exact(SourceHoistWalk.run_length _ _ _ _ _ Left).
 - exact(SourceHoistWalk.run_length _ _ _ _ _ Right).
 - exact(SourceHoistTargetShape.run_keeps _ _ _ _ _ Left Below).
 - exact(SourceHoistTargetShape.run_keeps _ _ _ _ _ Right Below).
 - exact(SourceHoistTargetShape.run_labels _ _ _ _ _ Left).
 - exact(SourceHoistTargetShape.run_labels _ _ _ _ _ Right).
 - intro position.
   rewrite(SourceHoistReach.exact_reach index left before roots leftFinal Left Below LeftBounds Roots position).
   rewrite(SourceHoistReach.exact_reach index right before roots rightFinal Right Below RightBounds Roots position).
   rewrite(reach before left right roots Same position);reflexivity.
Qed.
End SourceHoistWalkExtensional.
Print Assumptions SourceHoistWalkExtensional.runs.
