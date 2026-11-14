(** The actual declaration lookup is the serial cut lookup below the window end. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax ExportC ExportLookupCongruence ExportRoundsCounters ExportRoundsCounterOrder
 ExportRoundsPages ExportRoundsSelector ExportRoundsLaterContext ExportRoundsWindow ExportRoundsDeclarations
 ExportRoundsPublishedLookup ExportRoundsWindowGoodTables.
Import ListNotations ExportRoundsCounters ExportRoundsCounterOrder ExportRoundsSelector.
Unset Implicit Arguments.
Module ExportRoundsDeclarationView.
Lemma cut A kind prior seg lo hi(table:nat->option A)b j:
 (forall k,table k=ExportRoundsPublishedLookup.pageView A prior seg lo hi k)->b<=hi->
 lookup A kind(ExportRoundsDeclarations.view A prior seg lo)b j=lookup A kind table b j.
Proof.
 intros View Bound;unfold lookup;destruct(j<?b)eqn:Inside;[|reflexivity].
 apply Nat.ltb_lt in Inside;rewrite View;unfold ExportRoundsDeclarations.view,ExportRoundsPublishedLookup.pageView.
 assert(Before:(j<?hi)=true)by(apply Nat.ltb_lt;lia);rewrite Before;reflexivity.
Qed.
Theorem declaration P W P' ct d:ExportRoundsWindowGoodTables.View P W P'->Le ct(ExportRoundsWindow.cEnd W)->
 ExportC.declOf(ExportRoundsDeclarations.lk P W ct)d=ExportC.declOf(cutLk(ExportRoundsPages.tabs P')ct)d.
Proof.
 intros View[N[L E]];apply ExportLookupCongruence.declaration;intro j;cbn[ExportRoundsDeclarations.lk ExportC.name ExportC.expr cutLk].
 - unfold ExportRoundsDeclarations.vN;apply cut with(hi:=names(ExportRoundsWindow.cEnd W));[exact(View Name Names)|exact N].
 - unfold ExportRoundsDeclarations.vE;apply cut with(hi:=expressions(ExportRoundsWindow.cEnd W));[exact(View Expr Expressions)|exact E].
Qed.
End ExportRoundsDeclarationView.
Print Assumptions ExportRoundsDeclarationView.declaration.
