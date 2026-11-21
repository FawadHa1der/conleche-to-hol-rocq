(** Removing an actual distinct scheduler token preserves exactly the
    other pending tokens. This is bookkeeping for the source decrement,
    with no added runtime positivity test. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceSchedulerDependencyTokens.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerTokenRemoval.
Module T:=SourceSchedulerDependencyTokens.
Theorem available token pending:In token pending->exists rest,T.take token pending=Some rest.
Proof.
 induction pending as[|head rest IH];intro Member;[contradiction|].
 cbn[T.take];destruct(token=?head)eqn:Equal;[eexists;reflexivity|].
 apply Nat.eqb_neq in Equal;destruct Member as[Same|Member];[congruence|].
 destruct(IH Member)as[next Run];rewrite Run;eexists;reflexivity.
Qed.
Theorem contents token pending:NoDup pending->forall rest,T.take token pending=Some rest->
 forall x,In x rest<->x<>token /\ In x pending.
Proof.
 intro Unique;induction Unique as[|head tail Fresh Unique IH];intros rest Run x;[discriminate|].
 cbn[T.take]in Run;destruct(token=?head)eqn:Equal.
 - apply Nat.eqb_eq in Equal;subst token;injection Run as Same;subst rest;cbn[In];intuition congruence.
 - apply Nat.eqb_neq in Equal;destruct(T.take token tail)as[next|]eqn:Tail;[|discriminate].
   injection Run as Same;subst rest;cbn[In];rewrite(IH next eq_refl x);intuition congruence.
Qed.
Definition Pending(original used remaining:list nat):=NoDup remaining /\
 (forall x,In x remaining<->In x original /\ ~In x used).
Lemma initial original:NoDup original->Pending original[]original.
Proof. intro Unique;split;[exact Unique|intro x;cbn[In];tauto]. Qed.
Theorem next original used remaining token:Pending original used remaining->
 In token original->~In token used->exists rest,T.take token remaining=Some rest /\
 Pending original(token::used)rest /\ length remaining=S(length rest).
Proof.
 intros[Unique Members]InOriginal Fresh.
 destruct(available token remaining ltac:(apply Members;tauto))as[rest Run].
 exists rest;split;[exact Run|split].
 - split;[eapply T.take_distinct;[exact Unique|exact Run]|intro x].
   rewrite(contents token remaining Unique rest Run x),Members;cbn[In];intuition congruence.
 - eapply T.take_size;exact Run.
Qed.
End SourceSchedulerTokenRemoval.
Print Assumptions SourceSchedulerTokenRemoval.next.
