(** Complete source recDeps value computation: expression-name scan,
    actual base lookup and gate filter, pinned quicksort, then the exact
    adjacent-dedup fold. Dependency uniqueness is derived here. *)
From Stdlib Require Import Lists.List Sorting.Sorted Sorting.Permutation Arith.PeanoNat.
From ConLeche Require Import Syntax SourceInstallDependencyFilter SourceInstallDependencyDedup
 SourceInstallDependencyDistinct SourceDependencyQSort.
Unset Implicit Arguments.
Module SourceInstallRecordDependencies.
Module F:=SourceInstallDependencyFilter.
Module D:=SourceInstallDependencyDedup.
Module Q:=SourceDependencyQSort.
Definition run hash base gate k decl:=D.run(Q.all(F.candidates hash base gate k decl)).
Theorem members hash base gate k decl value:In value(run hash base gate k decl)<->In value(F.candidates hash base gate k decl).
Proof.
 unfold run;rewrite D.members;split;intro Member.
 - eapply Permutation_in;[apply Q.run_perm|exact Member].
 - eapply Permutation_in;[apply Permutation_sym;apply Q.run_perm|exact Member].
Qed.
Theorem distinct hash base gate k decl:NoDup(run hash base gate k decl).
Proof. apply SourceInstallDependencyDistinct.source_distinct. Qed.
Theorem ascending hash base gate k decl:StronglySorted Nat.lt(run hash base gate k decl).
Proof. apply SourceInstallDependencyDistinct.strict;apply SourceInstallDependencyDistinct.source_sorted. Qed.
Theorem earlier hash base gate k decl:Forall(fun d=>d<k /\ (k<=gate \/ gate<d))(run hash base gate k decl).
Proof.
 rewrite Forall_forall;intros d Member;apply members in Member.
 pose proof(F.candidates_earlier hash base gate k decl)as Earlier;rewrite Forall_forall in Earlier;apply Earlier;exact Member.
Qed.
End SourceInstallRecordDependencies.
Print Assumptions SourceInstallRecordDependencies.distinct.
Print Assumptions SourceInstallRecordDependencies.earlier.
