(** Complete source Good/Dense characterization: good filled window tables
    and successful declaration builders imply the exact ordered serial fold. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC ExportStreamScan ExportRoundBuilders
 ExportRoundsCounters ExportRoundsCounterOrder ExportRoundsTagged ExportRoundsGood ExportRoundsGoodTables
 ExportRoundsGoodGaps ExportRoundsHolds ExportRoundsLineOK ExportRoundsAllOK.
Import ListNotations ScanTypes ExportRoundsCounterOrder ExportRoundsTagged ExportRoundsGood ExportRoundsLineOK.
Unset Implicit Arguments.
Module ExportRoundsGoodSerial.
Lemma line_ok T c r t j v:idAt t r=Some j->atTable c t<=j->
 (forall k,atTable c t<=k->k<j->tableAt T t k=None)->tableAt T t j=Some v->
 lineVal ExportC.Failure(ExportC.ParseFailure ExportC.InvalidStringLiteral)
  (ExportRoundBuilders.fromExport(ExportRoundsCounters.cutLk T c))r=Some(inr v)->LineOK T c r.
Proof.
 intros Id Low Gap Value Built;destruct r,t;
 cbn[idAt wt ExportRoundsRecordKeys.ExportRoundsRecordKeys.idAt]in Id;try discriminate;inversion Id;subst j;
 cbn[lineVal]in Built;injection Built as Built;apply mapped in Built as[x[Built->]];
 cbn[LineOK atTable tableAt]in *;split;[exact Low| |exact Low| |exact Low|];split.
 - intros k Bound High;specialize(Gap k Bound High);destruct(ExportRoundsCounters.tabNames T k);[discriminate|reflexivity].
 - exists x;split;[destruct(ExportRoundsCounters.tabNames T i);inversion Value;reflexivity|exact Built].
 - intros k Bound High;specialize(Gap k Bound High);destruct(ExportRoundsCounters.tabLevels T k);[discriminate|reflexivity].
 - exists x;split;[destruct(ExportRoundsCounters.tabLevels T i);inversion Value;reflexivity|exact Built].
 - intros k Bound High;specialize(Gap k Bound High);destruct(ExportRoundsCounters.tabExpressions T k);[discriminate|reflexivity].
 - exists x;split;[destruct(ExportRoundsCounters.tabExpressions T i);inversion Value;reflexivity|exact Built].
Qed.
Definition DeclsOK G T:=forall p d,nth_error(records G)p=Some(LRDecl d)->
 exists value,ExportC.declOf(ExportRoundsCounters.cutLk T(ctr G p))d=inr value.
Theorem all_ok G T:GoodTabs G T->DeclsOK G T->ExportRoundsAllOK.AllOK T(start G)(records G).
Proof.
 intros GT Declarations;apply ExportRoundsAllOK.forall_lines;intros p r Found.
 assert(TableCase:forall t j,idAt t r=Some j->LineOK T(ctr G p)r).
 { intros t j Id;destruct(ExportRoundsGoodTables.line_exact G T p r t j GT Found Id)as[v[Value Built]].
   apply line_ok with(t:=t)(j:=j)(v:=v);try assumption.
   - exact(proj1(binding(start G)(records G)p r t j(increasing G T GT)Found Id)).
   - intros k Low High;apply ExportRoundsGoodGaps.table_none with(G:=G)(p:=p)(r:=r)(i:=j);assumption. }
 destruct r.
 - exact(TableCase N i eq_refl).
 - exact(TableCase L i eq_refl).
 - exact(TableCase E i eq_refl).
 - apply(Declarations p d);exact Found.
 - exact I.
 - exact I.
Qed.
Theorem serial G T st number:GoodTabs G T->DeclsOK G T->ExportRoundsHolds.Holds st T(start G)->exists next,
 ExportStreamScan.applyList st(records G)number=inr(next,number+length(records G))/\
 ExportRoundsHolds.Holds next T(ExportRoundsCounters.stepAll(start G)(records G))/\
 st_decls next=ExportRoundsAllOK.declsAlong T(start G)(records G)(st_decls st).
Proof. intros GT Declarations Held;apply ExportRoundsAllOK.serial;[apply all_ok;assumption|exact Held]. Qed.
End ExportRoundsGoodSerial.
Print Assumptions ExportRoundsGoodSerial.serial.
