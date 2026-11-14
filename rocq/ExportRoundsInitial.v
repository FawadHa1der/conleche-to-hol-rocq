(** The exact initial paged name/level/expr tables agree with the source
    serial parse state, including every out-of-range lookup. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Frontend ExportC ExportRoundsCounters ExportRoundsPages.
Unset Implicit Arguments.
Module ExportRoundsInitial.
Theorem names i:ExportRoundsPages.get _ (ExportRoundsPages.names ExportRoundsPages.initial)i=
 table_get(st_names StateD_init)i.
Proof. destruct i;reflexivity. Qed.
Theorem levels i:ExportRoundsPages.get _ (ExportRoundsPages.levels ExportRoundsPages.initial)i=
 table_get(st_levels StateD_init)i.
Proof. destruct i;reflexivity. Qed.
Theorem expressions i:ExportRoundsPages.get _ (ExportRoundsPages.expressions ExportRoundsPages.initial)i=
 table_get(st_exprs StateD_init)i.
Proof. reflexivity. Qed.
Theorem cut_names i:ExportC.name(ExportRoundsCounters.cutLk(ExportRoundsPages.tabs ExportRoundsPages.initial)ExportRoundsCounters.initial)i=
 ExportC.name(ExportC.stateLk StateD_init)i.
Proof. destruct i;reflexivity. Qed.
Theorem cut_levels i:ExportC.level(ExportRoundsCounters.cutLk(ExportRoundsPages.tabs ExportRoundsPages.initial)ExportRoundsCounters.initial)i=
 ExportC.level(ExportC.stateLk StateD_init)i.
Proof. destruct i;reflexivity. Qed.
Theorem cut_expressions i:ExportC.expr(ExportRoundsCounters.cutLk(ExportRoundsPages.tabs ExportRoundsPages.initial)ExportRoundsCounters.initial)i=
 ExportC.expr(ExportC.stateLk StateD_init)i.
Proof. destruct i;reflexivity. Qed.
End ExportRoundsInitial.
Print Assumptions ExportRoundsInitial.cut_names.
Print Assumptions ExportRoundsInitial.cut_levels.
Print Assumptions ExportRoundsInitial.cut_expressions.
