(** Actual round0Go, factored into its record branch and a list-tail loop.
    The source equation below recovers the original indexed recursion.
    Inhabited fillers are explicit; successful observations do not depend on them. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax ScanTypes ExportRoundsPages ExportRoundsCounters
 ExportRoundsBuilder ExportRoundsZeroLookup ExportRoundBuilders.
Import ListNotations ScanTypes ExportRoundsBuilder ExportRoundsZeroLookup.
Unset Implicit Arguments.
Module ExportRoundsZero.
Record Defaults:=mkDefaults{defaultName:Name;defaultLevel:Level;defaultExpr:Expr}.
Record Pend:=mkPend{pos:nat;kn:nat;kl:nat;ke:nat;slot:nat;waitChunk:nat;waitKey:nat;waitTable:WT}.
Record R0:=mkR0{names:TB Name;levels:TB Level;expressions:TB Expr;pend:list Pend;progress:nat;bad:bool}.
Definition finish s b:=mkR0(names s)(levels s)(expressions s)(pend s)(progress s)b.
Definition pendingLine p s lateSlot c k t:=mkPend p(length(data(names s)))(length(data(levels s)))
 (length(data(expressions s)))lateSlot c k t.
Definition initial:=mkR0(blank Name)(blank Level)(blank Expr)[]0 false.
Definition look A default pg c0 c table(t:TB A)j:=
 r0Look A default pg c0 c table(data t)(late t)(first t)(ids t)(bound t)j.
Definition lk defaults P c0 c s:=ExportRoundBuilders.mkLk Miss
 (look Name(defaultName defaults)(ExportRoundsPages.names P)(ExportRoundsCounters.names c0)c NameTable(names s))
 (look Level(defaultLevel defaults)(ExportRoundsPages.levels P)(ExportRoundsCounters.levels c0)c LevelTable(levels s))
 (look Expr(defaultExpr defaults)(ExportRoundsPages.expressions P)(ExportRoundsCounters.expressions c0)c ExprTable(expressions s)).
Definition outOfOrder A(t:TB A)id:=negb(length(data t)=?0)&&(id<?bound t).
Definition step defaults P c0 c p record s:=
 let L:=lk defaults P c0 c s in match record with
 |LRName id x=>if outOfOrder Name(names s)id then finish s true else
   match ExportRoundBuilders.nameOf Miss L x with
   |inr v=>mkR0(push Name(names s)id v false)(levels s)(expressions s)(pend s)(S(progress s))false
   |inl(Defer wc wk wt)=>mkR0(push Name(names s)id(defaultName defaults)true)(levels s)(expressions s)
     (pend s++[pendingLine p s(pending(names s))wc wk wt])(progress s)false
   |inl Fail=>finish s true end
 |LRLevel id x=>if outOfOrder Level(levels s)id then finish s true else
   match ExportRoundBuilders.levelOf Miss L x with
   |inr v=>mkR0(names s)(push Level(levels s)id v false)(expressions s)(pend s)(S(progress s))false
   |inl(Defer wc wk wt)=>mkR0(names s)(push Level(levels s)id(defaultLevel defaults)true)(expressions s)
     (pend s++[pendingLine p s(pending(levels s))wc wk wt])(progress s)false
   |inl Fail=>finish s true end
 |LRExpr id x=>if outOfOrder Expr(expressions s)id then finish s true else
   match ExportRoundBuilders.exprOf Miss Fail L x with
   |inr v=>mkR0(names s)(levels s)(push Expr(expressions s)id v false)(pend s)(S(progress s))false
   |inl(Defer wc wk wt)=>mkR0(names s)(levels s)(push Expr(expressions s)id(defaultExpr defaults)true)
     (pend s++[pendingLine p s(pending(expressions s))wc wk wt])(progress s)false
   |inl Fail=>finish s true end
 |_=>finish s false end.
Fixpoint runList defaults P c0 c p records s:=match records with
 |[]=>finish s false
 |r::rs=>let next:=step defaults P c0 c p r s in
   if bad next then next else runList defaults P c0 c(S p)rs next end.
Definition go defaults P c0 c records p s:=runList defaults P c0 c p(skipn p records)s.
Definition round0 defaults P c0 c records:=go defaults P c0 c records 0 initial.
Lemma skip_cons A(default:A)records p:p<length records->
 skipn p records=nth p records default::skipn(S p)records.
Proof.
 revert records;induction p as[|p IH];intros[|x xs]Bound;cbn[length]in Bound;try lia;
 cbn[skipn nth];[reflexivity|apply IH;lia].
Qed.
Theorem source defaults P c0 c records p s:go defaults P c0 c records p s=
 if p<?length records then let next:=step defaults P c0 c p(nth p records LRBlank)s in
  if bad next then next else go defaults P c0 c records(S p)next
 else finish s false.
Proof.
 unfold go;destruct(p<?length records)eqn:Inside.
 - apply Nat.ltb_lt in Inside;rewrite(skip_cons LineRec LRBlank records p Inside);reflexivity.
 - apply Nat.ltb_ge in Inside;rewrite skipn_all2 by exact Inside;reflexivity.
Qed.
Theorem order_guard A(t:TB A)id:outOfOrder A t id=false<->Fits A t id.
Proof.
 unfold outOfOrder,Fits;rewrite Bool.andb_false_iff,Bool.negb_false_iff,Nat.eqb_eq,Nat.ltb_ge;reflexivity.
Qed.
End ExportRoundsZero.
Print Assumptions ExportRoundsZero.source.
