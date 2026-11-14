(** A successful actual declaration walk proves every serial builder succeeds,
    and returns exactly those declarations in their original order. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ScanTypes ExportC ExportRoundsCounters ExportRoundsCounterOrder
 ExportRoundsPages ExportRoundsWindow ExportRoundsDeclarations ExportRoundsDeclarationView
 ExportRoundsWindowGoodTables ExportRoundsLineOK ExportRoundsAllOK.
Import ListNotations ScanTypes ExportRoundsCounters ExportRoundsCounterOrder.
Unset Implicit Arguments.
Module ExportRoundsDeclarationSpec.
Fixpoint Declared T ct records:Prop:=match records with
 |[]=>True|LRDecl d::rs=>(exists value,ExportC.declOf(cutLk T ct)d=inr value)/\Declared T ct rs
 |r::rs=>Declared T(step ct r)rs end.
Theorem at_record T records:forall ct p d,Declared T ct records->nth_error records p=Some(LRDecl d)->
 exists value,ExportC.declOf(cutLk T(ctrAt ct records p))d=inr value.
Proof.
 induction records as[|r rs IH];intros ct[|p]d All Found;cbn[nth_error]in Found;try discriminate.
 - inversion Found;subst r;exact(proj1 All).
 - apply IH;[destruct r;try exact All;exact(proj2 All)|exact Found].
Qed.
Lemma le_trans a b c:Le a b->Le b c->Le a c.
Proof. unfold Le;intuition lia. Qed.
Theorem run P W P' records:forall ct acc ds,ExportRoundsWindowGoodTables.View P W P'->Increasing ct records->
 Le(stepAll ct records)(ExportRoundsWindow.cEnd W)->ExportRoundsDeclarations.runList P W records ct acc=Some ds->
 ds=ExportRoundsAllOK.declsAlong(ExportRoundsPages.tabs P')ct records acc/\Declared(ExportRoundsPages.tabs P')ct records.
Proof.
 induction records as[|r rs IH];intros ct acc ds View Inc End Run.
 - inversion Run;split;reflexivity||exact I.
 - destruct Inc as[Fit Tail].
   assert(Range:Le ct(ExportRoundsWindow.cEnd W)).
   {apply le_trans with(b:=stepAll ct(r::rs));[apply ExportRoundsCounters.monotone;split;assumption|exact End]. }
   destruct r;cbn[ExportRoundsDeclarations.runList]in Run.
   all:try(exact(IH _ acc ds View Tail End Run)).
   rewrite(ExportRoundsDeclarationView.declaration P W P' ct d View Range)in Run.
   destruct(ExportC.declOf(cutLk(ExportRoundsPages.tabs P')ct)d)as[err|v]eqn:Built;[discriminate|].
   destruct(IH ct(acc++[v])ds View Tail End Run)as[Output Rest].
   split;[cbn[ExportRoundsAllOK.declsAlong ExportRoundsLineOK.lineDecl];rewrite Built;exact Output|].
   split;[exists v;exact Built|exact Rest].
Qed.
End ExportRoundsDeclarationSpec.
Print Assumptions ExportRoundsDeclarationSpec.run.
