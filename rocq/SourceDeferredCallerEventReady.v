(** Source traces retain the ready-history provenance of successful
    removals. Other source events carry no returned queue key. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceDeferredCallerProgram SourceDeferredCallerTraceShapes.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDeferredCallerEventReady.
Definition Allowed(ready:list nat)(event:SourceDeferredCallerProgram.Event):Prop:=
 match event with SourceDeferredCallerProgram.Removed(Some key)=>In key ready|_=>True end.
Definition Good ready events:=Forall(Allowed ready)events.
Theorem monotone before after events:incl before after->Good before events->Good after events.
Proof.
 intros Included All;induction All;[constructor|constructor;[|exact IHAll]].
 destruct x;try exact I;destruct answer;[apply Included;exact H|exact I].
Qed.
Theorem pop events key:SourceDeferredCallerProgram.Runs SourceDeferredCallerProgram.pop events(SourceDeferredCallerProgram.Return(Some key))->forall ready,Good ready events->In key ready.
Proof.
 intros Run ready All;pose proof(SourceDeferredCallerTraceShapes.pop_exact events(Some key)Run)as Shape.
 unfold SourceDeferredCallerTraceShapes.PopTrace in Shape;destruct Shape as[[_ Impossible]|[value[Nonzero Events]]];[discriminate|].
 rewrite Events in All;inversion All as[|a l A Tail];subst;inversion Tail as[|b l' B Tail'];subst;inversion Tail' as[|c l'' C Tail''];subst;exact C.
Qed.
End SourceDeferredCallerEventReady.
Print Assumptions SourceDeferredCallerEventReady.pop.
