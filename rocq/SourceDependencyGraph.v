(** The constructed dependency array is exactly the reverse of recDeps.
    Its rows are duplicate-free, ascending, in bounds and strictly later
    than their source record. Initial counts and cursor tokens therefore
    describe the same graph used by the actual release walk. *)
From Stdlib Require Import Lists.List Sorting.Sorted Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourceInstallDependencyCounts SourceDependencyGroupedChunk
 SourceDependencyArrayAssembly SourceDependencyEdgeAssembly SourceInstallChunkInitialization.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyGraph.
Module D:=SourceInstallDependencyCounts.
Module E:=SourceDependencyEdgeAssembly.
Module A:=SourceDependencyArrayAssembly.
Module C:=SourceDependencyGroupedChunk.
Module J:=SourceInstallChunkInitialization.
Lemma member hash base gate ds key k:C.member hash base gate ds key k=true<->In key(D.dependencies hash base gate ds k).
Proof. unfold C.member;destruct(in_dec Nat.eq_dec key(D.dependencies hash base gate ds k));intuition discriminate. Qed.
Theorem reverse hash base gate ds n key k:
 In k(E.dependents hash base gate ds n key)<->k<n /\ In key(D.dependencies hash base gate ds k).
Proof. unfold E.dependents;rewrite filter_In,in_seq,member;intuition lia. Qed.
Theorem later hash base gate ds n key:
 Forall(fun k=>key<k /\ k<n)(E.dependents hash base gate ds n key).
Proof.
 rewrite Forall_forall;intros k Member;apply reverse in Member;destruct Member as[Inside Dependency];split;[|exact Inside].
 pose proof(D.earlier hash base gate ds k)as Earlier;rewrite Forall_forall in Earlier;exact(Earlier key Dependency).
Qed.
Definition run hash base gate ds jobs:=A.run hash base gate ds(length ds)(J.parts jobs)(J.fineParts jobs).
Theorem source hash base gate ds jobs key:key<length ds->exists row,
 nth_error(run hash base gate ds jobs)key=Some row /\ NoDup row /\ StronglySorted Nat.lt row /\
 Forall(fun k=>key<k /\ k<length ds)row /\
 (forall k,In k row<->k<length ds /\ In key(D.dependencies hash base gate ds k)).
Proof.
 intro Inside;exists(E.dependents hash base gate ds(length ds)key).
 split;[apply A.read;[apply J.parts_positive|apply J.fine_positive|exact Inside]|].
 split;[apply E.no_duplicate|].
 split;[apply E.ascending|].
 split;[apply later|intro k;apply reverse].
Qed.
Theorem size hash base gate ds jobs:length(run hash base gate ds jobs)=length ds.
Proof. apply A.size;[apply J.parts_positive|apply J.fine_positive]. Qed.
End SourceDependencyGraph.
Print Assumptions SourceDependencyGraph.source.
