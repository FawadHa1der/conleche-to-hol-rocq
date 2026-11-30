(** Finite traces of the literal nextReady control. The companion shared
    execution theorems supply the events from actual call replies. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerNextReadyControl SourceSchedulerNextReadyPrelude.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerNextReadyTrace.
Module N:=SourceSchedulerNextReadyControl.
Module P:=SourceSchedulerNextReadyPrelude.
Inductive Runs(n:nat):N.State->list N.Event->N.State->Prop:=
 |done:forall s,Runs n s[]s
 |more:forall s event mid events out,N.advance n s event=Some mid->Runs n mid events out->Runs n s(event::events)out.
Theorem append n s first mid second out:Runs n s first mid->Runs n mid second out->Runs n s(first++second)out.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply more;[exact H|apply IHRun;exact Tail]]. Qed.
Theorem one n s event out:N.advance n s event=Some out->Runs n s[event]out.
Proof. intro Step;eapply more;[exact Step|constructor]. Qed.
Theorem two n s first mid second out:N.advance n s first=Some mid->N.advance n mid second=Some out->Runs n s[first;second]out.
Proof. intros First Second;eapply more;[exact First|apply one;exact Second]. Qed.
Theorem prelude n low high stopped popped choice:P.ControlPath n low high stopped popped choice->
 Runs n(N.mkState low high N.Stop)(N.ReadStop stopped::match popped with None=>[]|Some result=>[N.Popped result]end)choice.
Proof.
 intros[mid[Read Rest]];destruct popped as[result|].
 - destruct Rest as[False Pop];eapply two;[exact Read|exact Pop].
 - destruct Rest as[True Equal];subst choice;apply one;exact Read.
Qed.
Theorem bounded n s events out:Runs n s events out->N.Bounded n s->N.Bounded n out.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply N.bound;exact H]. Qed.
End SourceSchedulerNextReadyTrace.
Print Assumptions SourceSchedulerNextReadyTrace.prelude.
