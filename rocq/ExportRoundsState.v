(** Accepted increasing serial records establish the concrete table bounds
    used by the actual rounds parser's cut lookups. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC ExportFastDriver ExportStreamScan ExportRoundsCounters.
Import ListNotations ScanTypes ExportRoundsCounters.
Unset Implicit Arguments.
Module ExportRoundsState.
Lemma extend A table cut index(value:A):Bounded A table cut->cut<=index->
 Bounded A((index,value)::table)(S index).
Proof.
 intros Bound Index;constructor;[cbn;lia|].
 eapply Forall_impl;[|exact Bound];intros[key entry]Below;cbn[fst]in *;lia.
Qed.
Theorem apply_line st c record next:StateBound st c->fits c record=true->
 ExportC.applyLine st record=inr next->StateBound next(step c record).
Proof.
 intros[N[L E]]Fit;destruct record as[i r|i r|i r|r| |];cbn[fits]in Fit;try apply Nat.leb_le in Fit;
 unfold ExportC.applyLine.
 - destruct(ExportC.nameOf(ExportC.stateLk st)r)as[reason|value];[discriminate|];cbn[ExportC.bind].
   destruct(ExportC.fresh ExportC.Names(st_names st)i);[discriminate|];intro Run;inversion Run;subst next.
   unfold StateBound;cbn[step st_names st_levels st_exprs names levels expressions];split;[apply extend with(cut:=names c);assumption|auto].
 - destruct(ExportC.fresh ExportC.Levels(st_levels st)i);[discriminate|];cbn[ExportC.bind].
   destruct(ExportC.levelOf(ExportC.stateLk st)r);intro Run;inversion Run;subst next.
   unfold StateBound;cbn[step st_names st_levels st_exprs names levels expressions];split;[exact N|split;[apply extend with(cut:=levels c);assumption|exact E]].
 - destruct(ExportC.fresh ExportC.Expressions(st_exprs st)i);[discriminate|];cbn[ExportC.bind].
   destruct(ExportC.exprOf(ExportC.stateLk st)r);intro Run;inversion Run;subst next.
   unfold StateBound;cbn[step st_names st_levels st_exprs names levels expressions];split;[exact N|split;[exact L|apply extend with(cut:=expressions c);assumption]].
 - destruct(ExportC.declOf(ExportC.stateLk st)r);intro Run;inversion Run;subst next;split;[exact N|auto].
 - intro Run;inversion Run;subst next;split;[exact N|auto].
 - intro Run;inversion Run;subst next;split;[exact N|auto].
Qed.
Theorem apply_record st c record next number:StateBound st c->fits c record=true->
 ExportFastDriver.applyRecord st number record=inr next->StateBound next(step c record).
Proof.
 intros Bound Fit;unfold ExportFastDriver.applyRecord;destruct(ExportC.applyLine st record)as[reason|value]eqn:Applied;[discriminate|].
 intro Run;inversion Run;subst value;eapply apply_line;eassumption.
Qed.
Theorem apply_list records:forall st c number next lineNo,StateBound st c->Increasing c records->
 ExportStreamScan.applyList st records number=inr(next,lineNo)->StateBound next(stepAll c records).
Proof.
 induction records as[|r rs IH];intros st c number next lineNo Bound Order;cbn[ExportStreamScan.applyList stepAll].
 - intro Run;inversion Run;subst next;exact Bound.
 - destruct Order as[Fit Rest].
   destruct(ExportFastDriver.applyRecord st(S number)r)as[reason|nextSt]eqn:Applied;[discriminate|].
   apply IH;[eapply apply_record;eassumption|exact Rest].
Qed.
End ExportRoundsState.
Print Assumptions ExportRoundsState.apply_list.
