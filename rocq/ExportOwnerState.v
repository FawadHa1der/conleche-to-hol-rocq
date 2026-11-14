(** Exact value contents retained by an owner, including its previous and
    current table arrays. Runtime persistence marks do not change these values. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax ExportStreamScan ExportRoundsPages ExportRoundsCounters ExportRoundsBuilder
 ExportRoundsZero ExportRoundsWindowRound ExportRoundsPendingRun ExportRoundsPending ExportOwnerEquality.
Import ListNotations.
Unset Implicit Arguments.
Module ExportOwnerState.
Record Mine width:=mkMine{mineBytes:list nat;mineScan:ExportStreamScan.Chunk;mineScanOK:mineScan=ExportStreamScan.scanChunk width mineBytes}.
Arguments mineBytes{width}_ . Arguments mineScan{width}_ .
Definition scanned width b:=mkMine width b(ExportStreamScan.scanChunk width b)eq_refl.
Record Keep:=mkKeep{keepNames:list Name;keepLevels:list Level;keepExprs:list Expr}.
Definition noKeep:=mkKeep[][][].
Record Hold:=mkHold{heldNames:ExportRoundsBuilder.TB Name;heldLevels:ExportRoundsBuilder.TB Level;heldExprs:ExportRoundsBuilder.TB Expr;heldOutput:Keep}.
Definition noHold:=mkHold(ExportRoundsBuilder.blank Name)(ExportRoundsBuilder.blank Level)(ExportRoundsBuilder.blank Expr)noKeep.
Record Cur defaults width:=mkCur{
 curBytes:list nat;curScan:ExportStreamScan.Chunk;curScanOK:curScan=ExportStreamScan.scanChunk width curBytes;
 curPrior:ExportRoundsPages.Prior;curStart:ExportRoundsCounters.Ctr;curChunk:nat;curPending:list ExportRoundsZero.Pend;
 curPendingOK:ExportRoundsWindowRound.PendOK defaults curPrior curStart curChunk(ExportStreamScan.records curScan)curPending;
 input:Keep;held:Hold;previous:Hold}.
Arguments curBytes{defaults width}_ . Arguments curScan{defaults width}_ . Arguments curPrior{defaults width}_ .
Arguments curStart{defaults width}_ . Arguments curChunk{defaults width}_ . Arguments curPending{defaults width}_ .
Arguments input{defaults width}_ . Arguments held{defaults width}_ . Arguments previous{defaults width}_ .
Definition isCurrent defaults width(x:Cur defaults width)P c0:=ExportOwnerEquality.current(curPrior x)(curStart x)P c0.
Theorem current_eq defaults width(x:Cur defaults width)P c0:isCurrent defaults width x P c0=true->curStart x=c0/\curPrior x=P.
Proof. apply ExportOwnerEquality.current_eq. Qed.
Theorem zero_pending defaults P c0 c recs:ExportRoundsWindowRound.PendOK defaults P c0 c recs(ExportRoundsZero.pend(ExportRoundsZero.round0 defaults P c0 c recs)).
Proof. intro Good;exact(ExportRoundsPendingRun.pending_spec defaults P c0 c recs Good). Qed.
Definition start defaults width(P:ExportRoundsPages.Prior)c0 c(m:Mine width)fin:Cur defaults width:=
 let o:=ExportRoundsZero.round0 defaults P c0 c(ExportStreamScan.records(mineScan m))in
 mkCur defaults width(mineBytes m)(mineScan m)(mineScanOK width m)P c0 c(ExportRoundsZero.pend o)
 (zero_pending defaults P c0 c(ExportStreamScan.records(mineScan m)))noKeep
 (mkHold(ExportRoundsZero.names o)(ExportRoundsZero.levels o)(ExportRoundsZero.expressions o)noKeep)fin.
End ExportOwnerState.
Print Assumptions ExportOwnerState.start.
