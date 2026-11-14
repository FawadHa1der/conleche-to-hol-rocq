(** Actual Prior.toState reconstruction preserves every serial table lookup
    and reaches the same source parse result when a window falls back. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ExportRoundsCounters ExportRoundsPages ExportRoundsToTable ExportRoundsTableLookup
 ExportRoundsHolds ExportRoundsPublishedPages ExportRoundsWindowPublication ExportRoundsGlobal ExportStateEquiv ExportSourceReached.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsFallbackState.
Theorem held P c ds:ExportRoundsWindowPublication.PriorInv P c->
 ExportRoundsHolds.Holds(ExportRoundsToTable.toState P c ds)(ExportRoundsPages.tabs P)c.
Proof.
 intros[N[L E]];constructor;intro j;cbn[ExportRoundsToTable.toState st_names st_levels st_exprs ExportRoundsPages.tabs ExportRoundsCounters.tabNames ExportRoundsCounters.tabLevels ExportRoundsCounters.tabExpressions].
 - apply ExportRoundsTableLookup.get with(bound:=ExportRoundsCounters.names c)(size:=ExportRoundsPages.count(ExportRoundsPages.names P));exact(proj1 N).
 - apply ExportRoundsTableLookup.get with(bound:=ExportRoundsCounters.levels c)(size:=ExportRoundsPages.count(ExportRoundsPages.levels P));exact(proj1 L).
 - apply ExportRoundsTableLookup.get with(bound:=ExportRoundsCounters.expressions c)(size:=ExportRoundsPages.count(ExportRoundsPages.expressions P));exact(proj1 E).
Qed.
Theorem equiv a b T c:ExportRoundsHolds.Holds a T c->ExportRoundsHolds.Holds b T c->st_decls a=st_decls b->ExportStateEquiv.Equiv a b.
Proof.
 intros[AN AL AE][BN BL BE]D;constructor;[intro j;rewrite AN,BN;reflexivity|intro j;rewrite AL,BL;reflexivity|intro j;rewrite AE,BE;reflexivity|exact D].
Qed.
Theorem reached width g:ExportRoundsGlobal.GOK width g->
 ExportSourceReached.Reached width(ExportRoundsToTable.toState(ExportRoundsGlobal.prior g)(ExportRoundsGlobal.counters g)(ExportRoundsGlobal.declarations g))[]
 (ExportRoundsGlobal.lineNo g)(ExportRoundsGlobal.total g).
Proof.
 intros[st[Reached[Held[Decls Prior]]]];apply ExportSourceReached.equiv with(a:=st).
 - apply ExportSourceReached.stronger;exact Reached.
 - apply equiv with(T:=ExportRoundsPages.tabs(ExportRoundsGlobal.prior g))(c:=ExportRoundsGlobal.counters g).
   + exact Held.
   + apply held;exact Prior.
   + exact Decls.
Qed.
End ExportRoundsFallbackState.
Print Assumptions ExportRoundsFallbackState.reached.
