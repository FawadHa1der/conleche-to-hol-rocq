(** The source pending-line invariant records the original position, all three
    prefix counts, and the real late slot allocated by round zero. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ScanTypes ExportRoundsBuilder ExportRoundsChunkTable ExportRoundsZeroLookup ExportRoundsZero ExportRoundsRecordKeys.
Import ListNotations ScanTypes ExportRoundsZeroLookup ExportRoundsZero.
Unset Implicit Arguments.
Module ExportRoundsPending.
Definition LateAt A(t:ExportRoundsBuilder.TB A)k slot:=k<length(ExportRoundsBuilder.data t)/\
 ExportRoundsChunkTable.byteN(ExportRoundsBuilder.late t)k=1/\nth k(ExportRoundsBuilder.slots t)0=slot.
Definition RecordOK recs p n l e pe:=pos pe<p/\
 kn pe=length(ExportRoundsRecordKeys.idsT NameTable(firstn(pos pe)recs))/\
 kl pe=length(ExportRoundsRecordKeys.idsT LevelTable(firstn(pos pe)recs))/\
 ke pe=length(ExportRoundsRecordKeys.idsT ExprTable(firstn(pos pe)recs))/\
 match nth_error recs(pos pe)with
 |Some(LRName _ _)=>LateAt Name n(kn pe)(slot pe)
 |Some(LRLevel _ _)=>LateAt Level l(kl pe)(slot pe)
 |Some(LRExpr _ _)=>LateAt Expr e(ke pe)(slot pe)|_=>False end.
Definition PendI recs p ps n l e:=forall pe,In pe ps->RecordOK recs p n l e pe.
Definition Invariant recs p s:=PendI recs p(pend s)(names s)(levels s)(expressions s).
Theorem old_slot A t values id value waiting:ExportRoundsBuilder.Inv A t values->forall k slot,
 LateAt A t k slot->LateAt A(ExportRoundsBuilder.push A t id value waiting)k slot.
Proof.
 intros I k slot[Inside[Late Slot]];destruct I as[Rep Strict Last LateLength SlotLength Slots].
 unfold LateAt;cbn[ExportRoundsBuilder.push ExportRoundsBuilder.data ExportRoundsBuilder.late ExportRoundsBuilder.slots];split.
 - rewrite length_app;cbn[length];lia.
 - unfold ExportRoundsChunkTable.byteN in *;rewrite app_nth1 by lia;split;[exact Late|].
   rewrite app_nth1 by lia;exact Slot.
Qed.
Theorem new_slot A t values id value:ExportRoundsBuilder.Inv A t values->
 LateAt A(ExportRoundsBuilder.push A t id value true)(length(ExportRoundsBuilder.data t))(ExportRoundsBuilder.pending t).
Proof.
 intros I;destruct I as[Rep Strict Last LateLength SlotLength Slots];unfold LateAt;
 cbn[ExportRoundsBuilder.push ExportRoundsBuilder.data ExportRoundsBuilder.late ExportRoundsBuilder.slots];split.
 - rewrite length_app;cbn[length];lia.
 - unfold ExportRoundsChunkTable.byteN;rewrite<-LateLength,nth_middle;split;[reflexivity|].
   rewrite LateLength,<-SlotLength,nth_middle;reflexivity.
Qed.
Theorem mono recs p q ps n l e n' l' e':PendI recs p ps n l e->p<=q->
 (forall k s,LateAt Name n k s->LateAt Name n' k s)->
 (forall k s,LateAt Level l k s->LateAt Level l' k s)->
 (forall k s,LateAt Expr e k s->LateAt Expr e' k s)->PendI recs q ps n' l' e'.
Proof.
 intros Old Before N L E pe In;destruct(Old pe In)as[Pos[Nc[Lc[Ec Slot]]]];split;[lia|].
 split;[exact Nc|split;[exact Lc|split;[exact Ec|]]].
 destruct(nth_error recs(pos pe))as[r|];[destruct r|];cbn in Slot|-*;auto.
Qed.
Theorem append recs p ps n l e pe:PendI recs p ps n l e->RecordOK recs p n l e pe->PendI recs p(ps++[pe])n l e.
Proof.
 intros Old New x Inside;apply in_app_or in Inside as[Inside|Inside];[apply Old;exact Inside|].
 cbn[In]in Inside;destruct Inside as[<-|Impossible];[exact New|contradiction].
Qed.
Theorem initial recs:Invariant recs 0 ExportRoundsZero.initial.
Proof. intros pe Inside;contradiction. Qed.
End ExportRoundsPending.
Print Assumptions ExportRoundsPending.mono.
