(** Each recognized ground dependency produces the same complete target
    vector before and after UTF-8 interpretation of string literals. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceHoistIndex SourceHoistTargets SourceHoistTargetBounds
 SourceHoistWalkExtensional SourceHoistDecodedIndex.
Import ListNotations SourceHoistDecodedIndex.
Unset Implicit Arguments.
Module SourceHoistDecodedGround.
Theorem ground raw rich index target name:
 Related raw rich->List.length target=List.length raw->SourceHoistTargetBounds.TargetBelow(S index)target->
 SourceHoistTargets.ground rich index target name=SourceHoistTargets.ground raw index target name.
Proof.
 intros Relation Length Below.
 pose proof(Forall2_length Relation)as SameLength.
 assert(RichLength:List.length target=List.length rich)by lia.
 pose proof(SourceHoistDecodedIndex.build raw rich Relation)as Build.
 destruct(SourceHoistIndex.get(SourceHoistIndex.build raw)name)as[root|]eqn:Lookup.
 2:{ unfold SourceHoistTargets.ground;rewrite Build,Lookup;reflexivity. }
 destruct(index<?root)eqn:Later.
 2:{ unfold SourceHoistTargets.ground;rewrite Build,Lookup,Later;reflexivity. }
 pose proof(SourceHoistTargets.ground_runs raw index target name root Length Lookup Later)as RawRun.
 pose proof(SourceHoistTargets.ground_runs rich index target name root RichLength ltac:(rewrite Build;exact Lookup)Later)as RichRun.
 apply(SourceHoistWalkExtensional.runs index(SourceHoistIndex.edges rich index)(SourceHoistIndex.edges raw index)target[root]
 (SourceHoistTargets.ground rich index target name)(SourceHoistTargets.ground raw index target name)).
 - exact(SourceHoistDecodedIndex.edges raw rich Relation index).
 - exact Below.
 - intros current Inside;rewrite RichLength;apply SourceHoistIndex.edges_bound.
 - intros current Inside;rewrite Length;apply SourceHoistIndex.edges_bound.
 - constructor;[rewrite Length;exact(SourceHoistIndex.bounded raw name root Lookup)|constructor].
 - exact RichRun.
 - exact RawRun.
Qed.
Theorem grounds names raw rich index:Related raw rich->forall target,
 List.length target=List.length raw->SourceHoistTargetBounds.TargetBelow(S index)target->
 fold_left(SourceHoistTargets.ground rich index)names target=fold_left(SourceHoistTargets.ground raw index)names target.
Proof.
 intro Relation;induction names as[|name rest IH];intros target Length Below;cbn[fold_left];[reflexivity|].
 rewrite(ground raw rich index target name Relation Length Below);apply IH.
 - apply SourceHoistTargets.ground_length;exact Length.
 - apply SourceHoistTargetBounds.ground;try assumption;lia.
Qed.
End SourceHoistDecodedGround.
Print Assumptions SourceHoistDecodedGround.ground.
Print Assumptions SourceHoistDecodedGround.grounds.
