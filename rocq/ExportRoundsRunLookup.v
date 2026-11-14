(** The source run-to-table walk writes precisely its in-range keys and
    preserves all others, including missing page entries. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Frontend ExportRoundsRuns ExportRoundsPages ExportRoundsToTable.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsRunLookup.
Definition value A p r index:=ExportRoundsPages.atRank A p(ExportRoundsRuns.rankStart r+(index-ExportRoundsRuns.first r)).
Definition overlay A(candidate old:option A):=match candidate with Some v=>Some v|None=>old end.
Lemma insert_other A p r j table index:j<>index->
 table_get(ExportRoundsToTable.insert A p r j table)index=table_get table index.
Proof.
 intro Different;unfold ExportRoundsToTable.insert;destruct(ExportRoundsPages.atRank A p(ExportRoundsRuns.rankStart r+(j-ExportRoundsRuns.first r)));[|reflexivity].
 cbn[table_get];assert(Ne:(j=?index)=false)by(apply Nat.eqb_neq;assumption);rewrite Ne;reflexivity.
Qed.
Lemma insert_same A p r j table:table_get(ExportRoundsToTable.insert A p r j table)j=overlay A(value A p r j)(table_get table j).
Proof.
 unfold ExportRoundsToTable.insert,value;destruct(ExportRoundsPages.atRank A p(ExportRoundsRuns.rankStart r+(j-ExportRoundsRuns.first r)));[|reflexivity].
 cbn[table_get overlay];rewrite Nat.eqb_refl;reflexivity.
Qed.
Theorem earlier A fuel:forall p r cut j table index,index<j->
 table_get(ExportRoundsToTable.runFuel A fuel p r cut j table)index=table_get table index.
Proof.
 induction fuel as[|fuel IH];intros p r cut j table index Before;[reflexivity|];cbn[ExportRoundsToTable.runFuel].
 destruct((j<?ExportRoundsRuns.ending r)&&(j<?cut));[|reflexivity].
 rewrite IH by lia;apply insert_other;lia.
Qed.
Theorem outside A fuel:forall p r cut j table index,ExportRoundsRuns.ending r<=index\/cut<=index->
 table_get(ExportRoundsToTable.runFuel A fuel p r cut j table)index=table_get table index.
Proof.
 induction fuel as[|fuel IH];intros p r cut j table index Outside;[reflexivity|];cbn[ExportRoundsToTable.runFuel].
 destruct((j<?ExportRoundsRuns.ending r)&&(j<?cut))eqn:Advance;[|reflexivity].
 apply Bool.andb_true_iff in Advance as[End Cut];apply Nat.ltb_lt in End,Cut.
 rewrite IH by exact Outside;apply insert_other;lia.
Qed.
Theorem present A fuel:forall p r cut j table index,ExportRoundsRuns.ending r-j<=fuel->
 j<=index->index<ExportRoundsRuns.ending r->index<cut->
 table_get(ExportRoundsToTable.runFuel A fuel p r cut j table)index=overlay A(value A p r index)(table_get table index).
Proof.
 induction fuel as[|fuel IH];intros p r cut j table index Enough Start End Cut;[lia|].
 assert(Advance:((j<?ExportRoundsRuns.ending r)&&(j<?cut))=true)by(apply Bool.andb_true_iff;split;apply Nat.ltb_lt;lia).
 cbn[ExportRoundsToTable.runFuel];rewrite Advance;destruct(Nat.eq_dec j index).
 - subst index;rewrite earlier by lia;apply insert_same.
 - rewrite IH by lia;rewrite insert_other by assumption;reflexivity.
Qed.
Theorem runGo A p r cut j table index:
 table_get(ExportRoundsToTable.runGo A p r cut j table)index=
 if((j<=?index)&&(index<?ExportRoundsRuns.ending r))&&(index<?cut)
 then overlay A(value A p r index)(table_get table index)else table_get table index.
Proof.
 destruct(j<=?index)eqn:Start;destruct(index<?ExportRoundsRuns.ending r)eqn:End;destruct(index<?cut)eqn:Cut;cbn[andb].
 all:repeat match goal with
 |H:(_<=? _)=true|-_=>apply Nat.leb_le in H
 |H:(_<=? _)=false|-_=>apply Nat.leb_gt in H
 |H:(_<? _)=true|-_=>apply Nat.ltb_lt in H
 |H:(_<? _)=false|-_=>apply Nat.ltb_ge in H end.
 all:solve[apply present;lia|apply earlier;lia|apply outside;lia].
Qed.
End ExportRoundsRunLookup.
Print Assumptions ExportRoundsRunLookup.runGo.
