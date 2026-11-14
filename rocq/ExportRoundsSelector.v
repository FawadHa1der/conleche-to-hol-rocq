(** Source typed table selection, with tagged values and prior page observations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax ExportRoundsPages ExportRoundsCounters ExportRoundsCounterOrder ExportRoundsTagged ExportRoundsGood.
Import ExportRoundsCounterOrder ExportRoundsTagged ExportRoundsGood.
Unset Implicit Arguments.
Module ExportRoundsSelector.
Inductive Sel:Type->Type:=Names:Sel Name|Levels:Sel Level|Expressions:Sel Expr.
Definition table A(Sel:Sel A):Tb:=match Sel with Names=>N|Levels=>L|Expressions=>E end.
Definition inject A(Sel:Sel A):A->TV:=match Sel in Sel B return B->TV with
 |Names=>NameValue|Levels=>LevelValue|Expressions=>ExprValue end.
Definition pages A(Sel:Sel A):ExportRoundsPages.Prior->ExportRoundsPages.Pages A:=match Sel in Sel B return ExportRoundsPages.Prior->ExportRoundsPages.Pages B with
 |Names=>ExportRoundsPages.names|Levels=>ExportRoundsPages.levels|Expressions=>ExportRoundsPages.expressions end.
Theorem inject_tag A(Sel:Sel A)v:tag(inject A Sel v)=table A Sel.
Proof. destruct Sel;reflexivity. Qed.
Theorem prior_at A(Sel:Sel A)P j:tableAt(ExportRoundsPages.tabs P)(table A Sel)j=
 option_map(inject A Sel)(ExportRoundsPages.get A(pages A Sel P)j).
Proof. destruct Sel;reflexivity. Qed.
Theorem of_prior A(Sel:Sel A)G j v:j<atTable(start G)(table A Sel)->
 ExportRoundsPages.get A(pages A Sel(prior G))j=Some v->Good G j(inject A Sel v).
Proof.
 intros Low Value;apply GoodPrior with(t:=table A Sel);[exact Low|].
 rewrite prior_at,Value;reflexivity.
Qed.
End ExportRoundsSelector.
Print Assumptions ExportRoundsSelector.of_prior.
