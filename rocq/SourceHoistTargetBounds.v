(** Every target produced by the source traversal is an actual earlier
    scan position. This justifies bounded bucket indices and the physical
    zero-only test when scans visit source records in increasing order. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourceUsedConstants SourceHoistWalk SourceHoistIndex SourceHoistTargets.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistTargetBounds.
Definition TargetBelow bound(target:SourceHoistWalk.Target):=
 Forall(fun slot=>match slot with None=>True|Some i=>i<bound end)target.
Lemma weaken lower upper target:lower<=upper->TargetBelow lower target->TargetBelow upper target.
Proof.
 intros Order Before;unfold TargetBelow in *;rewrite Forall_forall in *;intros slot Member.
 specialize(Before slot Member);destruct slot;cbn in *;lia.
Qed.
Lemma mark bound target k i:TargetBelow bound target->i<bound->
 TargetBelow bound(SourceHoistWalk.mark k i target).
Proof.
 revert k;induction target as[|slot target IH];intros[|k]Before Inside;cbn[SourceHoistWalk.mark];try exact Before.
 - inversion Before;subst;constructor;assumption.
 - inversion Before as[|head tail Head Tail];subst;constructor;[exact Head|apply IH;assumption].
Qed.
Lemma run bound i edges target stack final:
 SourceHoistWalk.Run i edges target stack final->TargetBelow bound target->i<bound->TargetBelow bound final.
Proof. intro Run;induction Run;intros Before Inside;auto using mark. Qed.
Lemma ground bound ds i target name:
 List.length target=List.length ds->TargetBelow bound target->i<bound->
 TargetBelow bound(SourceHoistTargets.ground ds i target name).
Proof.
 intros Length Before Inside;unfold SourceHoistTargets.ground.
 destruct(SourceHoistIndex.get(SourceHoistIndex.build ds)name)as[j|]eqn:Found;[|exact Before].
 destruct(i<?j)eqn:Later;[|exact Before].
 pose proof(SourceHoistTargets.ground_runs ds i target name j Length Found Later)as Run.
 unfold SourceHoistTargets.ground in Run;rewrite Found,Later in Run.
 exact(run bound i (SourceHoistIndex.edges ds i) target [j] _ Run Before Inside).
Qed.
Lemma grounds names:forall bound ds i target,
 List.length target=List.length ds->TargetBelow bound target->i<bound->
 TargetBelow bound(fold_left(SourceHoistTargets.ground ds i)names target).
Proof.
 induction names as[|name names IH];intros bound ds i target Length Before Inside;cbn[fold_left];[exact Before|].
 apply IH;[apply SourceHoistTargets.ground_length;exact Length|apply ground;assumption|exact Inside].
Qed.
Lemma record bound ds i target declaration:
 List.length target=List.length ds->TargetBelow bound target->i<bound->
 TargetBelow bound(SourceHoistTargets.record ds i target declaration).
Proof.
 intros Length Before Inside;unfold SourceHoistTargets.record;destruct(SourceUsedConstants.operation declaration);[apply grounds;assumption|exact Before].
Qed.
Theorem scan records:forall bound ds i target,
 List.length target=List.length ds->TargetBelow bound target->i+List.length records<=bound->
 TargetBelow bound(SourceHoistTargets.scan ds i records target).
Proof.
 induction records as[|declaration records IH];intros bound ds i target Length Before Limit;cbn[SourceHoistTargets.scan];[exact Before|].
 cbn[List.length]in Limit;apply IH.
 - apply SourceHoistTargets.record_length;exact Length.
 - apply record;try assumption;lia.
 - lia.
Qed.
Lemma none_below n bound:TargetBelow bound(repeat None n).
Proof. induction n;cbn[repeat];constructor;auto. Qed.
Theorem targets_bounded ds:TargetBelow(List.length ds)(SourceHoistTargets.targets ds).
Proof.
 unfold SourceHoistTargets.targets;apply scan;[apply repeat_length| |lia].
 apply none_below.
Qed.
Theorem pending_zero i slot:
 (match slot with None=>True|Some t=>t<=i end)->
 SourceHoistWalk.pending i slot=match slot with None=>true|Some _=>false end.
Proof. destruct slot;cbn[SourceHoistWalk.pending];intro Before;[apply Nat.ltb_ge;exact Before|reflexivity]. Qed.
End SourceHoistTargetBounds.
Print Assumptions SourceHoistTargetBounds.targets_bounded.
