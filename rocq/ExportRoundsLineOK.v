(** Exact source Dense.LineOK and its serial state-update theorem. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC ExportRoundsCounters ExportRoundsHolds ExportLookupCongruence.
Import ListNotations ScanTypes ExportRoundsCounters ExportRoundsHolds.
Unset Implicit Arguments.
Module ExportRoundsLineOK.
Definition LineOK T c record:=match record with
 |LRName i r=>ExportRoundsCounters.names c<=i/\(forall j,ExportRoundsCounters.names c<=j->j<i->tabNames T j=None)/\
   exists v,tabNames T i=Some v/\ExportC.nameOf(cutLk T c)r=inr v
 |LRLevel i r=>ExportRoundsCounters.levels c<=i/\(forall j,ExportRoundsCounters.levels c<=j->j<i->tabLevels T j=None)/\
   exists v,tabLevels T i=Some v/\ExportC.levelOf(cutLk T c)r=inr v
 |LRExpr i r=>ExportRoundsCounters.expressions c<=i/\(forall j,ExportRoundsCounters.expressions c<=j->j<i->tabExpressions T j=None)/\
   exists v,tabExpressions T i=Some v/\ExportC.exprOf(cutLk T c)r=inr v
 |LRDecl d=>exists value,ExportC.declOf(cutLk T c)d=inr value
 |_=>True end.
Definition lineDecl T c record:=match record with
 |LRDecl d=>match ExportC.declOf(cutLk T c)d with inr value=>Some value|_=>None end|_=>None end.
Theorem serial_line T c record st:LineOK T c record->Holds st T c->exists next,
 ExportC.applyLine st record=inr next/\Holds next T(step c record)/\
 st_decls next=match lineDecl T c record with Some value=>st_decls st++[value]|None=>st_decls st end.
Proof.
 intros OK H;pose proof(lk_names st T c H)as N;pose proof(lk_levels st T c H)as L;pose proof(lk_expressions st T c H)as E.
 destruct H as[HN HL HE];destruct record;cbn[LineOK]in OK.
 - destruct OK as[Fit[Gap[v[Value Built]]]].
   exists(mkStateD((i,v)::st_names st)(st_levels st)(st_exprs st)(st_decls st));split.
   + cbn[ExportC.applyLine];rewrite(ExportLookupCongruence.names(ExportC.stateLk st)(cutLk T c)N r),Built.
     cbn[ExportC.bind];unfold ExportC.fresh;rewrite(bound_false Name(st_names st)(tabNames T)(ExportRoundsCounters.names c)i HN Fit);reflexivity.
   + split;[constructor;cbn[st_names st_levels st_exprs step ExportRoundsCounters.names ExportRoundsCounters.levels ExportRoundsCounters.expressions];[apply insert_cut with(cut:=ExportRoundsCounters.names c);assumption|exact HL|exact HE]|reflexivity].
 - destruct OK as[Fit[Gap[v[Value Built]]]].
   exists(mkStateD(st_names st)((i,v)::st_levels st)(st_exprs st)(st_decls st));split.
   + cbn[ExportC.applyLine];unfold ExportC.fresh;rewrite(bound_false Level(st_levels st)(tabLevels T)(ExportRoundsCounters.levels c)i HL Fit).
     cbn[ExportC.bind];rewrite(ExportLookupCongruence.levels(ExportC.stateLk st)(cutLk T c)N L r),Built;reflexivity.
   + split;[constructor;cbn[st_names st_levels st_exprs step ExportRoundsCounters.names ExportRoundsCounters.levels ExportRoundsCounters.expressions];[exact HN|apply insert_cut with(cut:=ExportRoundsCounters.levels c);assumption|exact HE]|reflexivity].
 - destruct OK as[Fit[Gap[v[Value Built]]]].
   exists(mkStateD(st_names st)(st_levels st)((i,v)::st_exprs st)(st_decls st));split.
   + cbn[ExportC.applyLine];unfold ExportC.fresh;rewrite(bound_false Expr(st_exprs st)(tabExpressions T)(ExportRoundsCounters.expressions c)i HE Fit).
     cbn[ExportC.bind];rewrite(ExportLookupCongruence.expressions(ExportC.stateLk st)(cutLk T c)N L E r),Built;reflexivity.
   + split;[constructor;cbn[st_names st_levels st_exprs step ExportRoundsCounters.names ExportRoundsCounters.levels ExportRoundsCounters.expressions];[exact HN|exact HL|apply insert_cut with(cut:=ExportRoundsCounters.expressions c);assumption]|reflexivity].
 - destruct OK as[value Built];exists(mkStateD(st_names st)(st_levels st)(st_exprs st)(st_decls st++[value]));split.
   + cbn[ExportC.applyLine];rewrite(ExportLookupCongruence.declaration(ExportC.stateLk st)(cutLk T c)N E d),Built;reflexivity.
   + split;[constructor;assumption|cbn[lineDecl st_decls];rewrite Built;reflexivity].
 - exists st;split;[reflexivity|split;[constructor;assumption|reflexivity]].
 - exists st;split;[reflexivity|split;[constructor;assumption|reflexivity]].
Qed.
End ExportRoundsLineOK.
Print Assumptions ExportRoundsLineOK.serial_line.
