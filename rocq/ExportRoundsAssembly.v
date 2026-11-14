(** Exact round-window assembly, validation and replacement of late arrays. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax ExportRoundsCounters ExportRoundsKeys ExportRoundsChunkTable ExportRoundsSegment
 ExportRoundsBuilder ExportRoundsZero ExportRoundsWindow ExportRoundsLater ExportRoundsStarts.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsAssembly.
Definition segment A a ts ks:=ExportRoundsSegment.mkSeg A ts ks(ExportRoundsStarts.go ks 0 a[a]).
Definition ofRound0 defaults c0 os:=ExportRoundsWindow.mkWin c0
 (segment Name(ExportRoundsCounters.names c0)(map(fun o=>ExportRoundsBuilder.tab Name(ExportRoundsZero.defaultName defaults)(ExportRoundsZero.names o))os)(map(fun o=>ExportRoundsBuilder.keys Name(ExportRoundsZero.names o))os))
 (segment Level(ExportRoundsCounters.levels c0)(map(fun o=>ExportRoundsBuilder.tab Level(ExportRoundsZero.defaultLevel defaults)(ExportRoundsZero.levels o))os)(map(fun o=>ExportRoundsBuilder.keys Level(ExportRoundsZero.levels o))os))
 (segment Expr(ExportRoundsCounters.expressions c0)(map(fun o=>ExportRoundsBuilder.tab Expr(ExportRoundsZero.defaultExpr defaults)(ExportRoundsZero.expressions o))os)(map(fun o=>ExportRoundsBuilder.keys Expr(ExportRoundsZero.expressions o))os))(length os).
Definition replace A(t:ExportRoundsChunkTable.CTab A)(pair:list A*list nat):=ExportRoundsChunkTable.mkCTab A
 (ExportRoundsChunkTable.initial t)(ExportRoundsChunkTable.late t)(ExportRoundsChunkTable.slots t)(fst pair)(snd pair).
Definition setLate A(s:ExportRoundsSegment.Seg A)lvs:=ExportRoundsSegment.mkSeg A
 (map(fun pair=>replace A(fst pair)(snd pair))(combine(ExportRoundsSegment.tabs s)lvs))
 (ExportRoundsSegment.keys s)(ExportRoundsSegment.starts s).
Definition setWindow W os:=ExportRoundsWindow.mkWin(ExportRoundsWindow.c0 W)
 (setLate Name(ExportRoundsWindow.names W)(map(fun o=>(ExportRoundsLater.vn o,ExportRoundsLater.dn o))os))
 (setLate Level(ExportRoundsWindow.levels W)(map(fun o=>(ExportRoundsLater.vl o,ExportRoundsLater.dl o))os))
 (setLate Expr(ExportRoundsWindow.expressions W)(map(fun o=>(ExportRoundsLater.ve o,ExportRoundsLater.de o))os))(ExportRoundsWindow.chunks W).
Definition firstOK A(s:ExportRoundsSegment.Seg A)c:=match nth_error(ExportRoundsSegment.keys s)c with
 |Some K=>(ExportRoundsKeys.count K=?0)||(nth c(ExportRoundsSegment.starts s)0<=?ExportRoundsKeys.first K)|None=>false end.
Definition after0 W os:=(length os=?ExportRoundsWindow.chunks W)&&forallb(fun c=>match nth_error os c with
 |Some o=>negb(ExportRoundsZero.bad o)&&firstOK Name(ExportRoundsWindow.names W)c&&
 firstOK Level(ExportRoundsWindow.levels W)c&&firstOK Expr(ExportRoundsWindow.expressions W)c|None=>false end)(seq 0(length os)).
Definition fullAt W c:=ExportRoundsChunkTable.full Name(nth c(ExportRoundsSegment.tabs(ExportRoundsWindow.names W))(ExportRoundsChunkTable.blank Name))&&
 ExportRoundsChunkTable.full Level(nth c(ExportRoundsSegment.tabs(ExportRoundsWindow.levels W))(ExportRoundsChunkTable.blank Level))&&
 ExportRoundsChunkTable.full Expr(nth c(ExportRoundsSegment.tabs(ExportRoundsWindow.expressions W))(ExportRoundsChunkTable.blank Expr)).
Theorem after0_chunk W os c o:after0 W os=true->nth_error os c=Some o->
 ExportRoundsZero.bad o=false/\firstOK Name(ExportRoundsWindow.names W)c=true/\
 firstOK Level(ExportRoundsWindow.levels W)c=true/\firstOK Expr(ExportRoundsWindow.expressions W)c=true.
Proof.
 intros Accepted Found;apply Bool.andb_true_iff in Accepted as[Count All];apply forallb_forall with(x:=c)in All.
 - rewrite Found in All;repeat rewrite Bool.andb_true_iff in All;destruct All as[[[Bad N]L]E].
   apply Bool.negb_true_iff in Bad;auto.
 - apply in_seq;split;[lia|apply nth_error_Some;rewrite Found;discriminate].
Qed.
Theorem set_size A(s:ExportRoundsSegment.Seg A)lvs:length lvs=length(ExportRoundsSegment.tabs s)->
 length(ExportRoundsSegment.tabs(setLate A s lvs))=length(ExportRoundsSegment.tabs s).
Proof. intro Len;cbn[setLate ExportRoundsSegment.tabs];rewrite length_map,length_combine,Len,Nat.min_id;reflexivity. Qed.
Lemma combine_at A B c:forall(xs:list A)(ys:list B)x y,nth_error xs c=Some x->nth_error ys c=Some y->nth_error(combine xs ys)c=Some(x,y).
Proof. induction c;intros[|a xs][|b ys]x y X Y;cbn[nth_error combine]in *;try discriminate;[inversion X;inversion Y;reflexivity|apply IHc;assumption]. Qed.
Theorem set_at A(s:ExportRoundsSegment.Seg A)lvs c t pair:nth_error(ExportRoundsSegment.tabs s)c=Some t->nth_error lvs c=Some pair->
 nth_error(ExportRoundsSegment.tabs(setLate A s lvs))c=Some(replace A t pair).
Proof. intros T Pair;cbn[setLate ExportRoundsSegment.tabs];rewrite nth_error_map,(combine_at _ _ c _ _ _ _ T Pair);reflexivity. Qed.
End ExportRoundsAssembly.
Print Assumptions ExportRoundsAssembly.after0_chunk.
Print Assumptions ExportRoundsAssembly.set_at.
