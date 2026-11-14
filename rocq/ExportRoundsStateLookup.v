(** The source Prior.toState handed to serial fallback has exactly the
    counter-cut lookups of the published pages. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Frontend ExportC ExportRoundsCounters ExportRoundsPages ExportRoundsRunInvariant ExportRoundsToTable ExportRoundsTableLookup.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsStateLookup.
Definition Valid p c:=
 ExportRoundsRunInvariant.RunsOK(ExportRoundsPages.runs(ExportRoundsPages.names p))(ExportRoundsCounters.names c)(ExportRoundsPages.count(ExportRoundsPages.names p))/\
 ExportRoundsRunInvariant.RunsOK(ExportRoundsPages.runs(ExportRoundsPages.levels p))(ExportRoundsCounters.levels c)(ExportRoundsPages.count(ExportRoundsPages.levels p))/\
 ExportRoundsRunInvariant.RunsOK(ExportRoundsPages.runs(ExportRoundsPages.expressions p))(ExportRoundsCounters.expressions c)(ExportRoundsPages.count(ExportRoundsPages.expressions p)).
Theorem names p c declarations i:Valid p c->
 ExportC.name(ExportC.stateLk(ExportRoundsToTable.toState p c declarations))i=
 ExportC.name(ExportRoundsCounters.cutLk(ExportRoundsPages.tabs p)c)i.
Proof.
 intros[N[L E]];change(ExportC.lookup ExportC.Names
  (ExportRoundsToTable.toTable _ (ExportRoundsPages.names p)(ExportRoundsCounters.names c))i=
  ExportRoundsCounters.lookup _ ExportC.Names(ExportRoundsPages.get _ (ExportRoundsPages.names p))(ExportRoundsCounters.names c)i).
 unfold ExportC.lookup,ExportRoundsCounters.lookup;rewrite(ExportRoundsTableLookup.get _ _ _ _ _ i N);reflexivity.
Qed.
Theorem levels p c declarations i:Valid p c->
 ExportC.level(ExportC.stateLk(ExportRoundsToTable.toState p c declarations))i=
 ExportC.level(ExportRoundsCounters.cutLk(ExportRoundsPages.tabs p)c)i.
Proof.
 intros[N[L E]];change(ExportC.lookup ExportC.Levels
  (ExportRoundsToTable.toTable _ (ExportRoundsPages.levels p)(ExportRoundsCounters.levels c))i=
  ExportRoundsCounters.lookup _ ExportC.Levels(ExportRoundsPages.get _ (ExportRoundsPages.levels p))(ExportRoundsCounters.levels c)i).
 unfold ExportC.lookup,ExportRoundsCounters.lookup;rewrite(ExportRoundsTableLookup.get _ _ _ _ _ i L);reflexivity.
Qed.
Theorem expressions p c declarations i:Valid p c->
 ExportC.expr(ExportC.stateLk(ExportRoundsToTable.toState p c declarations))i=
 ExportC.expr(ExportRoundsCounters.cutLk(ExportRoundsPages.tabs p)c)i.
Proof.
 intros[N[L E]];change(ExportC.lookup ExportC.Expressions
  (ExportRoundsToTable.toTable _ (ExportRoundsPages.expressions p)(ExportRoundsCounters.expressions c))i=
  ExportRoundsCounters.lookup _ ExportC.Expressions(ExportRoundsPages.get _ (ExportRoundsPages.expressions p))(ExportRoundsCounters.expressions c)i).
 unfold ExportC.lookup,ExportRoundsCounters.lookup;rewrite(ExportRoundsTableLookup.get _ _ _ _ _ i E);reflexivity.
Qed.
Theorem initial:ExportRoundsToTable.toState ExportRoundsPages.initial ExportRoundsCounters.initial[]=StateD_init.
Proof. reflexivity. Qed.
End ExportRoundsStateLookup.
Print Assumptions ExportRoundsStateLookup.names.
Print Assumptions ExportRoundsStateLookup.levels.
Print Assumptions ExportRoundsStateLookup.expressions.
Print Assumptions ExportRoundsStateLookup.initial.
