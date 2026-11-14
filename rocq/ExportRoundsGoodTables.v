(** Good final tables determine every asynchronous builder answer uniquely. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ScanTypes ExportC ExportRoundsPages ExportRoundsCounters
 ExportRoundsCounterOrder ExportRoundBuilders ExportRoundsTagged ExportRoundsGood.
Import ListNotations ScanTypes ExportRoundsCounterOrder ExportRoundsTagged ExportRoundsGood.
Unset Implicit Arguments.
Module ExportRoundsGoodTables.
Lemma prior_has G T t j v:GoodTabs G T->j<atTable(start G)t->
 tableAt(ExportRoundsPages.tabs(prior G))t j=Some v->Has T j v.
Proof.
 intros GT Low Value;unfold Has;rewrite(table_type(ExportRoundsPages.tabs(prior G))t j v Value).
 rewrite(keep G T GT t j Low);exact Value.
Qed.
Theorem good_has G T:GoodTabs G T->forall n,GoodPrefix G T n.
Proof.
 intros GT n;induction n as[|n IH];intros j v HG Before.
 - destruct HG as[t j v Low Prior|Err bad p j r t v Lk Found Id Values Range Run].
   + apply prior_has with(G:=G)(t:=t);assumption.
   + pose proof(line_type Err bad Lk r t j v Id Run)as Tag;rewrite Tag in Before.
     specialize(Before p r Found Id);lia.
 - destruct HG as[t j v Low Prior|Err bad p j r t v Lk Found Id Values Range Run].
   + apply prior_has with(G:=G)(t:=t);assumption.
   + pose proof(line_type Err bad Lk r t j v Id Run)as Tag;rewrite Tag in Before.
     assert(Pos:p<=n)by(pose proof(Before p r Found Id);lia).
     pose proof(line_mono Err ExportC.Failure bad(ExportC.ParseFailure ExportC.InvalidStringLiteral)Lk
       (ExportRoundBuilders.fromExport(ExportRoundsCounters.cutLk T(ctr G p)))r v
       (refs_ext G T n Err Lk p GT IH Pos Values Range)Run)as Built.
     assert(Low:atTable(start G)t<=j).
     { pose proof(binding(start G)(records G)p r t j(increasing G T GT)Found Id)as[Bound Next].
       pose proof(ge_start(start G)(records G)(increasing G T GT)p t);lia. }
     destruct(full G T GT t p r j Found Id)as[w Value].
     pose proof(good_line G T n p r t j w GT IH Pos Found Id(good G T GT t j w Low Value)
       (table_type T t j w Value))as Other.
     rewrite Built in Other;inversion Other;subst w;unfold Has;rewrite Tag;exact Value.
Qed.
Theorem all_good_has G T j v:GoodTabs G T->Good G j v->Has T j v.
Proof.
 intros GT HG;apply(good_has G T GT(length(records G))j v HG).
 intros q r Found Id;apply nth_error_Some;rewrite Found;discriminate.
Qed.
Theorem line_exact G T p r t j:GoodTabs G T->nth_error(records G)p=Some r->idAt t r=Some j->
 exists v,tableAt T t j=Some v/\lineVal ExportC.Failure(ExportC.ParseFailure ExportC.InvalidStringLiteral)
  (ExportRoundBuilders.fromExport(ExportRoundsCounters.cutLk T(ctr G p)))r=Some(inr v).
Proof.
 intros GT Found Id;destruct(full G T GT t p r j Found Id)as[v Value];exists v;split;[exact Value|].
 apply good_line with(n:=p)(t:=t)(j:=j);try assumption;try lia.
 - apply good_has;exact GT.
 - apply(good G T GT t j v);[|exact Value].
   pose proof(binding(start G)(records G)p r t j(increasing G T GT)Found Id)as[Bound Next].
   pose proof(ge_start(start G)(records G)(increasing G T GT)p t);lia.
 - apply table_type with(T:=T)(j:=j);exact Value.
Qed.
End ExportRoundsGoodTables.
Print Assumptions ExportRoundsGoodTables.all_good_has.
Print Assumptions ExportRoundsGoodTables.line_exact.
