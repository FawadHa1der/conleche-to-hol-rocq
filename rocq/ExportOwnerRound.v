(** Actual later-round owner replies and retained-state updates. Their evidence
    is derived from the current-window guard and executed roundR call. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax ExportStreamScan ExportRoundsZero ExportRoundsWindow ExportRoundsLater
 ExportRoundsChunkOffsets ExportRoundsSegment ExportRoundsChunkTable ExportRoundsWindowRound ExportRoundsLaterPending
 ExportOwnerReply ExportOwnerState ExportOwnerStart.
Import ListNotations ExportOwnerReply ExportOwnerState.
Unset Implicit Arguments.
Module ExportOwnerRound.
Definition Payload:Type:=(ExportRoundsLater.RR*nat)%type.
Definition RRQ defaults width P W c b(x:Payload):=ExportRoundsWindowRound.RRok defaults width P W c b(fst x).
Definition discard r:=ExportRoundsLater.mkRR(ExportRoundsLater.vn r)(ExportRoundsLater.dn r)
 (ExportRoundsLater.vl r)(ExportRoundsLater.dl r)(ExportRoundsLater.ve r)(ExportRoundsLater.de r)
 [][][][](ExportRoundsLater.progress r)(ExportRoundsLater.bad r).
Definition defaultPayload:Payload:=(ExportRoundsLater.mkRR[][][][][][][][][][]0 true,0).
Definition result defaults width P W(x:Cur defaults width):=
 ExportRoundsLater.roundR P W(curChunk x)(ExportStreamScan.records(curScan x))(curPending x).
Definition computed defaults width P W(x:Cur defaults width)(Same:curStart x=ExportRoundsWindow.c0 W/\curPrior x=P):ORes Payload(RRQ defaults width P W).
Proof.
 set(o:=result defaults width P W x).
 refine(mkORes Payload(RRQ defaults width P W)(curChunk x)(curBytes x)(negb(ExportRoundsLater.bad o))
 (discard o,length(ExportRoundsLater.pend o))_).
 intro OK;apply Bool.negb_true_iff in OK;destruct Same as[Start Prior].
 assert(Records:ExportRoundsChunkOffsets.recsOf width(curBytes x)=ExportStreamScan.records(curScan x)).
 {unfold ExportRoundsChunkOffsets.recsOf;rewrite<-(curScanOK defaults width x);reflexivity. }
 unfold RRQ,ExportRoundsWindowRound.RRok;cbn[fst];exists(curPending x);split.
 - rewrite Records,<-Start,<-Prior;exact(curPendingOK defaults width x).
 - rewrite Records;split;[reflexivity|exact OK].
Defined.
Definition reply defaults width P W(cur:option(Cur defaults width)):ORes Payload(RRQ defaults width P W).
Proof.
 destruct cur as[x|].
 - destruct(isCurrent defaults width x P(ExportRoundsWindow.c0 W))eqn:Current.
   + exact(computed defaults width P W x(current_eq defaults width x P(ExportRoundsWindow.c0 W)Current)).
   + exact(ExportOwnerStart.absent Payload(RRQ defaults width P W)defaultPayload(curChunk x)).
 - exact(ExportOwnerStart.absent Payload(RRQ defaults width P W)defaultPayload 0).
Defined.
Theorem pending defaults width P W(x:Cur defaults width):ExportRoundsWindowRound.PendOK defaults(curPrior x)(curStart x)(curChunk x)
 (ExportStreamScan.records(curScan x))(ExportRoundsLater.pend(result defaults width P W x)).
Proof.
 intro Good;apply ExportRoundsLaterPending.pending;exact(curPendingOK defaults width x Good).
Qed.
Definition next defaults width P W(x:Cur defaults width):Cur defaults width:=
 let o:=result defaults width P W x in
 let tn:=nth(curChunk x)(ExportRoundsSegment.tabs(ExportRoundsWindow.names W))(ExportRoundsChunkTable.blank Name)in
 let tl:=nth(curChunk x)(ExportRoundsSegment.tabs(ExportRoundsWindow.levels W))(ExportRoundsChunkTable.blank Level)in
 let te:=nth(curChunk x)(ExportRoundsSegment.tabs(ExportRoundsWindow.expressions W))(ExportRoundsChunkTable.blank Expr)in
 mkCur defaults width(curBytes x)(curScan x)(curScanOK defaults width x)(curPrior x)(curStart x)(curChunk x)(ExportRoundsLater.pend o)
 (pending defaults width P W x)(mkKeep(ExportRoundsChunkTable.values tn)(ExportRoundsChunkTable.values tl)(ExportRoundsChunkTable.values te))
 (mkHold(heldNames(held x))(heldLevels(held x))(heldExprs(held x))(mkKeep(ExportRoundsLater.vn o)(ExportRoundsLater.vl o)(ExportRoundsLater.ve o)))noHold.
End ExportOwnerRound.
Print Assumptions ExportOwnerRound.reply.
Print Assumptions ExportOwnerRound.next.
