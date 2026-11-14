(** Exact later-round pending execution, with its indexed source equation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax ScanTypes ExportRoundBuilders ExportRoundsCounters ExportRoundsPages
 ExportRoundsChunkTable ExportRoundsSegment ExportRoundsZeroLookup ExportRoundsZero ExportRoundsWindow
 ExportRoundsLaterLookup ExportRoundsSet.
Import ListNotations ScanTypes ExportRoundsZeroLookup ExportRoundsZero ExportRoundsWindow ExportRoundsLaterLookup.
Unset Implicit Arguments.
Module ExportRoundsLater.
Record RR:=mkRR{vn:list Name;dn:list nat;vl:list Level;dl:list nat;ve:list Expr;de:list nat;
 fn:list Name;fl:list Level;fe:list Expr;pend:list Pend;progress:nat;bad:bool}.
Definition isNone{A}(x:option A):=match x with None=>true|Some _=>false end.
Definition stillBlocked W G s e:=match waitTable e with
 |NoTable=>false
 |NameTable=>isNone(if waitChunk e=?chunk G then
   ExportRoundsChunkTable.slotGet Name(ExportRoundsWindow.dn G)(latn G)(lsn G)(vn s)(dn s)(waitKey e)
   else ExportRoundsSegment.getAt Name(names W)(waitChunk e)(waitKey e))
 |LevelTable=>isNone(if waitChunk e=?chunk G then
   ExportRoundsChunkTable.slotGet Level(ExportRoundsWindow.dl G)(latl G)(lsl G)(vl s)(dl s)(waitKey e)
   else ExportRoundsSegment.getAt Level(levels W)(waitChunk e)(waitKey e))
 |ExprTable=>isNone(if waitChunk e=?chunk G then
   ExportRoundsChunkTable.slotGet Expr(ExportRoundsWindow.de G)(late G)(lse G)(ve s)(de s)(waitKey e)
   else ExportRoundsSegment.getAt Expr(expressions W)(waitChunk e)(waitKey e))end.
Definition lk P W G s e:=ExportRoundBuilders.mkLk Miss
 (rLk Name(ExportRoundsPages.names P)(names W)(ExportRoundsCounters.names(c0 W))(chunk G)(ln G)(ExportRoundsWindow.kn G)
  (ExportRoundsWindow.dn G)(latn G)(lsn G)(vn s)(dn s)NameTable(ctrOf(ln G)(ExportRoundsWindow.kn G)(ExportRoundsZero.kn e)))
 (rLk Level(ExportRoundsPages.levels P)(levels W)(ExportRoundsCounters.levels(c0 W))(chunk G)(ll G)(ExportRoundsWindow.kl G)
  (ExportRoundsWindow.dl G)(latl G)(lsl G)(vl s)(dl s)LevelTable(ctrOf(ll G)(ExportRoundsWindow.kl G)(ExportRoundsZero.kl e)))
 (rLk Expr(ExportRoundsPages.expressions P)(expressions W)(ExportRoundsCounters.expressions(c0 W))(chunk G)(le G)(ExportRoundsWindow.ke G)
  (ExportRoundsWindow.de G)(late G)(lse G)(ve s)(de s)ExprTable(ctrOf(le G)(ExportRoundsWindow.ke G)(ExportRoundsZero.ke e))).
Definition finish s b:=mkRR(vn s)(dn s)(vl s)(dl s)(ve s)(de s)(fn s)(fl s)(fe s)(pend s)(progress s)b.
Definition keep s e:=mkRR(vn s)(dn s)(vl s)(dl s)(ve s)(de s)(fn s)(fl s)(fe s)(pend s++[e])(progress s)false.
Definition renew e wc wk wt:=mkPend(pos e)(ExportRoundsZero.kn e)(ExportRoundsZero.kl e)(ExportRoundsZero.ke e)(slot e)wc wk wt.
Definition step P W G recs e s:=if stillBlocked W G s e then keep s e else
 let L:=lk P W G s e in match nth_error recs(pos e)with
 |Some(LRName _ x)=>match ExportRoundBuilders.nameOf Miss L x with
   |inr v=>mkRR(ExportRoundsSet.set Name(vn s)(slot e)v)(ExportRoundsSet.set nat(dn s)(slot e)1)
     (vl s)(dl s)(ve s)(de s)(fn s++[v])(fl s)(fe s)(pend s)(S(progress s))false
   |inl(Defer wc wk wt)=>keep s(renew e wc wk wt)|inl Fail=>finish s true end
 |Some(LRLevel _ x)=>match ExportRoundBuilders.levelOf Miss L x with
   |inr v=>mkRR(vn s)(dn s)(ExportRoundsSet.set Level(vl s)(slot e)v)(ExportRoundsSet.set nat(dl s)(slot e)1)
     (ve s)(de s)(fn s)(fl s++[v])(fe s)(pend s)(S(progress s))false
   |inl(Defer wc wk wt)=>keep s(renew e wc wk wt)|inl Fail=>finish s true end
 |Some(LRExpr _ x)=>match ExportRoundBuilders.exprOf Miss Fail L x with
   |inr v=>mkRR(vn s)(dn s)(vl s)(dl s)(ExportRoundsSet.set Expr(ve s)(slot e)v)(ExportRoundsSet.set nat(de s)(slot e)1)
     (fn s)(fl s)(fe s++[v])(pend s)(S(progress s))false
   |inl(Defer wc wk wt)=>keep s(renew e wc wk wt)|inl Fail=>finish s true end
 |_=>finish s true end.
Fixpoint runList P W G recs ps s:=match ps with
 |[]=>finish s false|e::es=>let next:=step P W G recs e s in
  if bad next then next else runList P W G recs es next end.
Definition go P W G recs ps q s:=runList P W G recs(skipn q ps)s.
Definition initial W c:=
 let tn:=nth c(ExportRoundsSegment.tabs(names W))(ExportRoundsChunkTable.blank Name)in
 let tl:=nth c(ExportRoundsSegment.tabs(levels W))(ExportRoundsChunkTable.blank Level)in
 let te:=nth c(ExportRoundsSegment.tabs(expressions W))(ExportRoundsChunkTable.blank Expr)in
 mkRR(ExportRoundsChunkTable.values tn)(ExportRoundsChunkTable.done tn)
 (ExportRoundsChunkTable.values tl)(ExportRoundsChunkTable.done tl)
 (ExportRoundsChunkTable.values te)(ExportRoundsChunkTable.done te)[][][][]0 false.
Definition roundR P W c recs ps:=if empty ps then initial W c else go P W(geo W c)recs ps 0(initial W c).
Definition defaultPend:=mkPend 0 0 0 0 0 0 0 NoTable.
Theorem source P W G recs ps q s:go P W G recs ps q s=
 if q<?length ps then let next:=step P W G recs(nth q ps defaultPend)s in
  if bad next then next else go P W G recs ps(S q)next
 else finish s false.
Proof.
 unfold go;destruct(q<?length ps)eqn:Inside.
 - apply Nat.ltb_lt in Inside;rewrite(ExportRoundsZero.skip_cons Pend defaultPend ps q Inside);reflexivity.
 - apply Nat.ltb_ge in Inside;rewrite skipn_all2 by exact Inside;reflexivity.
Qed.
End ExportRoundsLater.
Print Assumptions ExportRoundsLater.source.
