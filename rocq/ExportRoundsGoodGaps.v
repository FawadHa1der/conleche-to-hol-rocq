(** Increasing window gaps contain no good entry and no completed-table value. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ScanTypes ExportRoundsPages ExportRoundsCounterOrder ExportRoundsTagged ExportRoundsGood.
Import ListNotations ScanTypes ExportRoundsCounterOrder ExportRoundsTagged ExportRoundsGood.
Unset Implicit Arguments.
Module ExportRoundsGoodGaps.
Theorem no_good G T p r t i j v:GoodTabs G T->nth_error(records G)p=Some r->idAt t r=Some i->
 atTable(ctr G p)t<=j->j<i->tag v=t->Good G j v->False.
Proof.
 intros GT Found Id Low High Tag HG;pose proof(ge_start(start G)(records G)(increasing G T GT)p t)as Start.
 destruct HG as[t0 j v PriorLow Prior|Err bad q j s t0 v Lk Other IdOther Values Range Run].
 - pose proof(table_type(ExportRoundsPages.tabs(prior G))t0 j v Prior)as SameTag;rewrite Tag in SameTag;subst t0.
   unfold ctr in Low;lia.
 - pose proof(line_type Err bad Lk s t0 j v IdOther Run)as SameTag;rewrite Tag in SameTag;subst t0.
   destruct(binding(start G)(records G)p r t i(increasing G T GT)Found Id)as[Before After].
   destruct(binding(start G)(records G)q s t j(increasing G T GT)Other IdOther)as[BeforeOther AfterOther].
   destruct(Nat.lt_trichotomy q p)as[Earlier|[Same|Later]].
   + pose proof(monotone(start G)(records G)(increasing G T GT)(S q)p ltac:(lia)t);unfold ctr in Low;lia.
   + subst q;rewrite Found in Other;inversion Other;subst s;rewrite Id in IdOther;inversion IdOther;lia.
   + pose proof(monotone(start G)(records G)(increasing G T GT)(S p)q ltac:(lia)t);lia.
Qed.
Theorem table_none G T p r t i j:GoodTabs G T->nth_error(records G)p=Some r->idAt t r=Some i->
 atTable(ctr G p)t<=j->j<i->tableAt T t j=None.
Proof.
 intros GT Found Id Low High;destruct(tableAt T t j)eqn:Value;[|reflexivity].
 exfalso;apply no_good with(G:=G)(T:=T)(p:=p)(r:=r)(t:=t)(i:=i)(j:=j)(v:=t0);try assumption.
 - apply table_type with(T:=T)(j:=j);exact Value.
 - apply(good G T GT t j t0);[|exact Value].
   pose proof(ge_start(start G)(records G)(increasing G T GT)p t);unfold ctr in Low;lia.
Qed.
End ExportRoundsGoodGaps.
Print Assumptions ExportRoundsGoodGaps.table_none.
