(** Project any interleaved live-machine execution to each actor's
    literal command trace. Invocation and reference ticks are internal;
    only an actual returned read supplies the source continuation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceLiveCommands SourceLiveMachine.
Import ListNotations.
Unset Implicit Arguments.
Module SourceLiveCommandHistory.
Module C:=SourceLiveCommands.
Module M:=SourceLiveMachine.
Inductive Event:=Read(field:C.Field)(index:nat)(answer:option nat)|Write(field:C.Field)(index value:nat).
Section Result.
Context(T:Type).
Definition erase(control:M.Control T):C.Program T:=match control with
 |M.Running _ program=>program
 |M.Reading _ field index next=>C.Get field index next
 |M.Loading _ field index next=>C.Load field index next
 |M.Writing _ field index value next=>C.Store field index value next end.
Inductive Step:C.Program T->Event->C.Program T->Prop:=
 |read:forall field index next answer,Step(C.Get field index next)(Read field index answer)(next answer)
 |load:forall field index next value,Step(C.Load field index next)(Read field index(Some value))(next value)
 |write:forall field index value next,Step(C.Store field index value next)(Write field index value)next.
Inductive Runs:C.Program T->list Event->C.Program T->Prop:=
 |done:forall p,Runs p[]p
 |more:forall p event mid events out,Step p event mid->Runs mid events out->Runs p(event::events)out.
Theorem append before first mid:Runs before first mid->forall second out,
 Runs mid second out->Runs before(first++second)out.
Proof. intro Run;induction Run;intros second last Tail;cbn[app];[exact Tail|eapply more;[exact H|apply IHRun;exact Tail]]. Qed.
Lemma local_same s owner next:M.actors T(M.local T s owner next)owner=next.
Proof. cbn[M.local M.actors];rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma local_other s owner next observer:observer<>owner->
 M.actors T(M.local T s owner next)observer=M.actors T s observer.
Proof. intro Different;cbn[M.local M.actors];apply Nat.eqb_neq in Different;rewrite Different;reflexivity. Qed.
Theorem one before after:M.Step T before after->forall observer,exists events,
 Runs(erase(M.actors T before observer))events(erase(M.actors T after observer)).
Proof.
 intro Actual;destruct Actual;intro observer.
 all:try(match goal with |- context[M.changed _ _ _ _ _]=>cbn[M.changed M.actors];exists[];constructor end).
 all:destruct(Nat.eq_dec observer owner)as[Equal|Different].
 all:try(subst observer;rewrite local_same,H;cbn[erase];eexists;eapply more;[constructor|constructor]).
 all:try(rewrite local_other by exact Different;cbn[M.changed M.actors];exists[];constructor).
 all:subst observer;rewrite local_same,H;cbn[erase];exists[];constructor.
Qed.
Theorem history before visits after:M.Trace T before visits after->forall observer,exists events,
 Runs(erase(M.actors T before observer))events(erase(M.actors T after observer)).
Proof.
 intro Actual;induction Actual as[s|s mid visits out First Rest IH];intro observer.
 - exists[];constructor.
 - destruct(one s mid First observer)as[prefix Before].
   destruct(IH observer)as[suffix After].
   exists(prefix++suffix);eapply append;eassumption.
Qed.
End Result.
End SourceLiveCommandHistory.
