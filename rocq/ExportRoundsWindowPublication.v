(** Actual completed windows publish valid prior tables through joined owner page slices. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax ExportRoundsCounters ExportRoundsCounterOrder ExportRoundsPages ExportRoundsSelector
 ExportRoundsZero ExportRoundsWindow ExportRoundsLaterContext ExportRoundsAssembly ExportRoundsWindowInvariant
 ExportRoundsWindowSegment ExportRoundsPublishedPages ExportRoundsPublishedLookup ExportRoundsPublishedInputs
 ExportRoundsPagePartition ExportRoundsPageSlices.
Import ListNotations ExportRoundsCounterOrder ExportRoundsSelector ExportRoundsWindowInvariant.
Unset Implicit Arguments.
Module ExportRoundsWindowPublication.
Definition PriorInv P c:=ExportRoundsPublishedPages.Inv Name(ExportRoundsPages.names P)(ExportRoundsCounters.names c)/\
 ExportRoundsPublishedPages.Inv Level(ExportRoundsPages.levels P)(ExportRoundsCounters.levels c)/\
 ExportRoundsPublishedPages.Inv Expr(ExportRoundsPages.expressions P)(ExportRoundsCounters.expressions c).
Theorem prior_select A(Sel:Sel A)P c:PriorInv P c->ExportRoundsPublishedPages.Inv A(pages A Sel P)(atTable c(table A Sel)).
Proof. intros[N[L E]];destruct Sel;assumption. Qed.
Definition default_for A(Sel:Sel A):ExportRoundsZero.Defaults->A:=match Sel in Sel B return ExportRoundsZero.Defaults->B with
 |Names=>ExportRoundsZero.defaultName|Levels=>ExportRoundsZero.defaultLevel|Expressions=>ExportRoundsZero.defaultExpr end.
Definition published A default P seg owners:=ExportRoundsPublishedPages.after A P seg
 (ExportRoundsPagePartition.join _ (ExportRoundsPageSlices.finSlice A default P seg owners)owners).
Definition prior_after defaults P W owners:=ExportRoundsPages.mkPrior
 (published Name(ExportRoundsZero.defaultName defaults)(ExportRoundsPages.names P)(ExportRoundsWindow.names W)owners)
 (published Level(ExportRoundsZero.defaultLevel defaults)(ExportRoundsPages.levels P)(ExportRoundsWindow.levels W)owners)
 (published Expr(ExportRoundsZero.defaultExpr defaults)(ExportRoundsPages.expressions P)(ExportRoundsWindow.expressions W)owners).
Theorem select_published A(Sel:Sel A)defaults P W owners:pages A Sel(prior_after defaults P W owners)=
 published A(default_for A Sel defaults)(pages A Sel P)(ExportRoundsLaterContext.segment A Sel W)owners.
Proof. destruct Sel;reflexivity. Qed.
Theorem publication defaults width P bs W owners:WinInv defaults width P bs W->
 (forall c,c<length bs->ExportRoundsAssembly.fullAt W c=true)->PriorInv P(ExportRoundsWindow.c0 W)->0<owners->
 forall A(Sel:Sel A),ExportRoundsPublishedPages.Inv A(pages A Sel(prior_after defaults P W owners))(atTable(ExportRoundsWindow.cEnd W)(table A Sel))/\
 forall j,ExportRoundsPages.get A(pages A Sel(prior_after defaults P W owners))j=
 ExportRoundsPublishedLookup.pageView A(pages A Sel P)(ExportRoundsLaterContext.segment A Sel W)
 (atTable(ExportRoundsWindow.c0 W)(table A Sel))(atTable(ExportRoundsWindow.cEnd W)(table A Sel))j.
Proof.
 intros Inv Full Prior Owners A Sel;rewrite select_published;unfold published.
 apply ExportRoundsPublishedInputs.owner_spec.
 - apply prior_select;exact Prior.
 - apply ExportRoundsWindowSegment.complete with(defaults:=defaults)(width:=width)(P:=P)(bs:=bs);assumption.
 - exact Owners.
Qed.
Theorem invariant defaults width P bs W owners:WinInv defaults width P bs W->
 (forall c,c<length bs->ExportRoundsAssembly.fullAt W c=true)->PriorInv P(ExportRoundsWindow.c0 W)->0<owners->
 PriorInv(prior_after defaults P W owners)(ExportRoundsWindow.cEnd W).
Proof.
 intros Inv Full Prior Owners;split;[exact(proj1(publication defaults width P bs W owners Inv Full Prior Owners Name Names))|split].
 - exact(proj1(publication defaults width P bs W owners Inv Full Prior Owners Level Levels)).
 - exact(proj1(publication defaults width P bs W owners Inv Full Prior Owners Expr Expressions)).
Qed.
End ExportRoundsWindowPublication.
Print Assumptions ExportRoundsWindowPublication.publication.
Print Assumptions ExportRoundsWindowPublication.invariant.
