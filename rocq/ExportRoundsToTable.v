(** Exact source Pages.toTable loops. List insertion represents finite-map
    overwrite through first-match lookup, including malformed/overlapping runs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax Frontend ExportRoundsRuns ExportRoundsCounters ExportRoundsPages.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsToTable.
Definition insert A(p:ExportRoundsPages.Pages A)(r:ExportRoundsRuns.Run)j table:=
 match ExportRoundsPages.atRank A p(ExportRoundsRuns.rankStart r+(j-ExportRoundsRuns.first r))with
 |Some value=>(j,value)::table|None=>table end.
Fixpoint runFuel A fuel(p:ExportRoundsPages.Pages A)r cut j table:=match fuel with
 |0=>table|S fuel=>if(j<?ExportRoundsRuns.ending r)&&(j<?cut)then
   runFuel A fuel p r cut(S j)(insert A p r j table)else table end.
Definition runGo A p r cut j table:=runFuel A(ExportRoundsRuns.ending r-j)p r cut j table.
Fixpoint rowsFuel A fuel(p:ExportRoundsPages.Pages A)cut k table:=match fuel with
 |0=>table|S fuel=>if k<?length(ExportRoundsPages.runs p)then
   let r:=nth k(ExportRoundsPages.runs p)ExportRoundsRuns.default in
   rowsFuel A fuel p cut(S k)(runGo A p r cut(ExportRoundsRuns.first r)table)else table end.
Definition runsGo A p cut k table:=rowsFuel A(length(ExportRoundsPages.runs p)-k)p cut k table.
Definition toTable A p cut:=runsGo A p cut 0[].
Definition toState(p:ExportRoundsPages.Prior)c declarations:=mkStateD
 (toTable _ (ExportRoundsPages.names p)(ExportRoundsCounters.names c))
 (toTable _ (ExportRoundsPages.levels p)(ExportRoundsCounters.levels c))
 (toTable _ (ExportRoundsPages.expressions p)(ExportRoundsCounters.expressions c))declarations.
Lemma run_irrelevant A fuel1:forall fuel2 p r cut j table,ExportRoundsRuns.ending r-j<=fuel1->ExportRoundsRuns.ending r-j<=fuel2->
 runFuel A fuel1 p r cut j table=runFuel A fuel2 p r cut j table.
Proof.
 induction fuel1 as[|fuel1 IH];intros fuel2 p r cut j table Enough1 Enough2.
 - destruct fuel2;[reflexivity|];cbn[runFuel];assert(Stop:(j<?ExportRoundsRuns.ending r)=false)by(apply Nat.ltb_ge;lia);rewrite Stop;reflexivity.
 - destruct fuel2.
   + cbn[runFuel];assert(Stop:(j<?ExportRoundsRuns.ending r)=false)by(apply Nat.ltb_ge;lia);rewrite Stop;reflexivity.
   + cbn[runFuel];destruct((j<?ExportRoundsRuns.ending r)&&(j<?cut))eqn:Advance;[|reflexivity].
     apply Bool.andb_true_iff in Advance as[Bound Cut];apply Nat.ltb_lt in Bound;apply IH;lia.
Qed.
Theorem run_source A p r cut j table:runGo A p r cut j table=
 if(j<?ExportRoundsRuns.ending r)&&(j<?cut)then runGo A p r cut(S j)(insert A p r j table)else table.
Proof.
 unfold runGo at 1;rewrite(run_irrelevant A(ExportRoundsRuns.ending r-j)(S(ExportRoundsRuns.ending r-j))p r cut j table)by lia.
 cbn[runFuel];destruct((j<?ExportRoundsRuns.ending r)&&(j<?cut))eqn:Advance;[|reflexivity].
 apply Bool.andb_true_iff in Advance as[Bound Cut];apply Nat.ltb_lt in Bound;apply run_irrelevant;lia.
Qed.
Lemma rows_irrelevant A fuel1:forall fuel2 p cut k table,length(ExportRoundsPages.runs p)-k<=fuel1->length(ExportRoundsPages.runs p)-k<=fuel2->
 rowsFuel A fuel1 p cut k table=rowsFuel A fuel2 p cut k table.
Proof.
 induction fuel1 as[|fuel1 IH];intros fuel2 p cut k table Enough1 Enough2.
 - destruct fuel2;[reflexivity|];cbn[rowsFuel];assert(Stop:(k<?length(ExportRoundsPages.runs p))=false)by(apply Nat.ltb_ge;lia);rewrite Stop;reflexivity.
 - destruct fuel2.
   + cbn[rowsFuel];assert(Stop:(k<?length(ExportRoundsPages.runs p))=false)by(apply Nat.ltb_ge;lia);rewrite Stop;reflexivity.
   + cbn[rowsFuel];destruct(k<?length(ExportRoundsPages.runs p))eqn:Advance;[|reflexivity].
     apply Nat.ltb_lt in Advance;apply IH;lia.
Qed.
Theorem rows_source A p cut k table:runsGo A p cut k table=
 if k<?length(ExportRoundsPages.runs p)then let r:=nth k(ExportRoundsPages.runs p)ExportRoundsRuns.default in
 runsGo A p cut(S k)(runGo A p r cut(ExportRoundsRuns.first r)table)else table.
Proof.
 unfold runsGo at 1;rewrite(rows_irrelevant A(length(ExportRoundsPages.runs p)-k)(S(length(ExportRoundsPages.runs p)-k))p cut k table)by lia.
 cbn[rowsFuel];destruct(k<?length(ExportRoundsPages.runs p))eqn:Advance;[|reflexivity].
 apply Nat.ltb_lt in Advance;apply rows_irrelevant;lia.
Qed.
Lemma run_bounded A fuel:forall p r cut j table,ExportRoundsCounters.Bounded A table cut->
 ExportRoundsCounters.Bounded A(runFuel A fuel p r cut j table)cut.
Proof.
 induction fuel as[|fuel IH];intros p r cut j table Bound;[exact Bound|];cbn[runFuel].
 destruct((j<?ExportRoundsRuns.ending r)&&(j<?cut))eqn:Advance;[|exact Bound].
 apply Bool.andb_true_iff in Advance as[_ Cut];apply Nat.ltb_lt in Cut;apply IH;unfold insert.
 destruct(ExportRoundsPages.atRank A p(ExportRoundsRuns.rankStart r+(j-ExportRoundsRuns.first r)));[constructor;[exact Cut|exact Bound]|exact Bound].
Qed.
Lemma rows_bounded A fuel:forall p cut k table,ExportRoundsCounters.Bounded A table cut->
 ExportRoundsCounters.Bounded A(rowsFuel A fuel p cut k table)cut.
Proof.
 induction fuel as[|fuel IH];intros p cut k table Bound;[exact Bound|];cbn[rowsFuel].
 destruct(k<?length(ExportRoundsPages.runs p));[apply IH;apply run_bounded;exact Bound|exact Bound].
Qed.
Theorem bounded A p cut:ExportRoundsCounters.Bounded A(toTable A p cut)cut.
Proof. apply rows_bounded;constructor. Qed.
Theorem state_bounded p c declarations:ExportRoundsCounters.StateBound(toState p c declarations)c.
Proof. split;[apply bounded|split;apply bounded]. Qed.
End ExportRoundsToTable.
Print Assumptions ExportRoundsToTable.run_source.
Print Assumptions ExportRoundsToTable.rows_source.
Print Assumptions ExportRoundsToTable.state_bounded.
