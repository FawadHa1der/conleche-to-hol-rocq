(** Per-target token projection of the actual interleaved release ledger.
    Each parent contributes at most once, and all projected tokens are
    actual earlier dependencies of the target record. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourceSchedulerReleaseGraph SourceSchedulerReleaseLedger
 SourceDependencyGraph SourceInstallDependencyCounts SourceSchedulerDependencyTokens.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerTargetTokens.
Module G:=SourceDependencyGraph.
Module L:=SourceSchedulerReleaseLedger.
Module R:=SourceSchedulerReleaseGraph.
Module D:=SourceInstallDependencyCounts.
Module T:=SourceSchedulerDependencyTokens.
Fixpoint run target(ledger:list(nat*nat)):=match ledger with
 |[]=>[]|(parent,key)::rest=>if key=?target then parent::run target rest else run target rest end.
Theorem members target ledger:forall parent,In parent(run target ledger)<->In(parent,target)ledger.
Proof.
 induction ledger as[|[p key]rest IH];intro parent;[reflexivity|].
 cbn[run];destruct(key=?target)eqn:Same.
 - apply Nat.eqb_eq in Same;subst key;cbn[In];rewrite IH;intuition congruence.
 - apply Nat.eqb_neq in Same;cbn[In];rewrite IH;intuition congruence.
Qed.
Theorem distinct target ledger:NoDup ledger->NoDup(run target ledger).
Proof.
 intro Unique;induction Unique as[|[parent key]rest Fresh Unique IH];[constructor|].
 cbn[run];destruct(key=?target)eqn:Same;[constructor;[|exact IH]|exact IH].
 apply Nat.eqb_eq in Same;subst key;intro Member;apply Fresh;apply(proj1(members target rest parent));exact Member.
Qed.
Theorem source hash base gate ds jobs refs out final ledger target:
 L.Runs(L.initial(G.run hash base gate ds jobs))refs[]out final ledger->
 NoDup(run target ledger) /\ incl(run target ledger)(D.dependencies hash base gate ds target) /\
 ~In target(run target ledger).
Proof.
 intro Run;assert(Included:incl(run target ledger)(D.dependencies hash base gate ds target)).
 {intros parent Member;apply members in Member;exact(proj2(R.consumed hash base gate ds jobs refs out final ledger Run parent target Member)). }
 split;[apply distinct;eapply R.distinct;exact Run|split;[exact Included|]].
 intro Member;pose proof(Included target Member)as Dependency;pose proof(D.earlier hash base gate ds target)as Before.
 rewrite Forall_forall in Before;pose proof(Before target Dependency);lia.
Qed.
Definition withCursor(passed:bool)target ledger:=if passed then target::run target ledger else run target ledger.
Theorem source_with_cursor hash base gate ds jobs refs out final ledger target passed:
 L.Runs(L.initial(G.run hash base gate ds jobs))refs[]out final ledger->
 NoDup(withCursor passed target ledger) /\ incl(withCursor passed target ledger)(T.initial hash base gate ds target).
Proof.
 intro Run;destruct(source hash base gate ds jobs refs out final ledger target Run)as[Unique[Included Fresh]].
 destruct passed;cbn[withCursor];split;[constructor;assumption| |exact Unique|].
 - intros value[Equal|Member];unfold T.initial;[left;exact Equal|right;apply Included;exact Member].
 - intros value Member;right;apply Included;exact Member.
Qed.
End SourceSchedulerTargetTokens.
Print Assumptions SourceSchedulerTargetTokens.source_with_cursor.
