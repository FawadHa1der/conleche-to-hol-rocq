(** A record's dependency tokens plus its distinct cursor token. The
    cursor token is represented by the record number itself: every
    computed dependency is earlier, so it cannot collide. This is proof
    bookkeeping, not an extra runtime guard in decCount. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourceInstallDependencyCounts SourceSchedulerCountCalls.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerDependencyTokens.
Module D:=SourceInstallDependencyCounts.
Module C:=SourceSchedulerCountCalls.
Definition initial hash base gate ds k:=k::D.dependencies hash base gate ds k.
Theorem initial_distinct hash base gate ds k:NoDup(initial hash base gate ds k).
Proof.
 constructor;[|apply D.distinct].
 intro Member;pose proof(D.earlier hash base gate ds k)as All;rewrite Forall_forall in All;pose proof(All k Member);lia.
Qed.
Theorem initial_size hash base gate ds k:length(initial hash base gate ds k)=D.value hash base gate ds k.
Proof. unfold initial,D.value;cbn[length];lia. Qed.
Fixpoint take token pending:=match pending with
 |[]=>None|head::rest=>if token=?head then Some rest else option_map(cons head)(take token rest)end.
Theorem take_size token pending:forall remaining,take token pending=Some remaining->length pending=S(length remaining).
Proof.
 induction pending as[|head rest IH];intros remaining Run;[discriminate|].
 cbn[take]in Run;destruct(token=?head).
 - injection Run as Equal;subst remaining;reflexivity.
 - destruct(take token rest)as[next|]eqn:Tail;[|discriminate].
   injection Run as Equal;subst remaining;cbn[length];rewrite(IH next eq_refl);reflexivity.
Qed.
Theorem take_subset token pending:forall remaining,take token pending=Some remaining->incl remaining pending.
Proof.
 induction pending as[|head rest IH];intros remaining Run;[discriminate|].
 cbn[take]in Run;destruct(token=?head).
 - injection Run as Equal;subst remaining;intros value Member;right;exact Member.
 - destruct(take token rest)as[next|]eqn:Tail;[|discriminate].
   injection Run as Equal;subst remaining;intros value[Equal|Member];[left;exact Equal|right;exact(IH next eq_refl value Member)].
Qed.
Theorem take_distinct token pending:NoDup pending->forall remaining,take token pending=Some remaining->NoDup remaining.
Proof.
 intro Distinct;induction Distinct as[|head rest Absent Distinct IH];intros remaining Run;[discriminate|].
 cbn[take]in Run;destruct(token=?head).
 - injection Run as Equal;subst remaining;exact Distinct.
 - destruct(take token rest)as[next|]eqn:Tail;[|discriminate].
   injection Run as Equal;subst remaining;constructor.
   + intro Member;apply Absent;exact(take_subset token rest next Tail head Member).
   + apply IH;reflexivity.
Qed.
Theorem last_reply owner pending remaining token ref:
 take token pending=Some remaining->C.Ready(length pending)ref->exists out,
 C.run owner ref=Some(out,length remaining=?0) /\ C.Ready(length remaining)out.
Proof.
 intros Removed Ready;pose proof(take_size token pending remaining Removed)as Size.
 destruct(C.complete owner(length pending)ref Ready)as[out[Run Valid]].
 replace(length pending-1)with(length remaining)in Run,Valid by lia;exists out;split;assumption.
Qed.
End SourceSchedulerDependencyTokens.
Print Assumptions SourceSchedulerDependencyTokens.initial_distinct.
Print Assumptions SourceSchedulerDependencyTokens.last_reply.
