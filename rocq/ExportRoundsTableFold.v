(** Indexed source page reconstruction is the ordered fold over its runs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsRuns ExportRoundsPages ExportRoundsToTable ExportStreamIndexed.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsTableFold.
Fixpoint fold A p cut rs table:=match rs with
 |[]=>table|r::rs=>fold A p cut rs(ExportRoundsToTable.runGo A p r cut(ExportRoundsRuns.first r)table)end.
Theorem fuel A fuel:forall p cut k table,length(ExportRoundsPages.runs p)-k<=fuel->
 ExportRoundsToTable.rowsFuel A fuel p cut k table=fold A p cut(skipn k(ExportRoundsPages.runs p))table.
Proof.
 induction fuel as[|fuel IH];intros p cut k table Enough.
 - rewrite skipn_all2 by lia;reflexivity.
 - cbn[ExportRoundsToTable.rowsFuel];destruct(k<?length(ExportRoundsPages.runs p))eqn:Inside.
   + apply Nat.ltb_lt in Inside;rewrite ExportStreamIndexed.drop_head with(default:=ExportRoundsRuns.default)by assumption.
     cbn[fold];apply IH;lia.
   + apply Nat.ltb_ge in Inside;rewrite skipn_all2 by lia;reflexivity.
Qed.
Theorem toTable A p cut:ExportRoundsToTable.toTable A p cut=fold A p cut(ExportRoundsPages.runs p)[].
Proof. unfold ExportRoundsToTable.toTable,ExportRoundsToTable.runsGo;rewrite fuel by lia;reflexivity. Qed.
End ExportRoundsTableFold.
Print Assumptions ExportRoundsTableFold.toTable.
