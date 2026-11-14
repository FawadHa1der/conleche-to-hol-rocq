(** Successful actual owner declaration passes discharge the whole window's
    serial declaration obligation, at the original line counters. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ScanTypes ExportC ExportRoundsCounters ExportRoundsCounterOrder
 ExportRoundsGood ExportRoundsSelector ExportRoundsPages ExportRoundsWindow ExportRoundsLaterContext
 ExportRoundsChunkOffsets ExportRoundsEmbedding ExportRoundsWindowInvariant ExportRoundsWindowStarts
 ExportRoundsWindowLimits ExportRoundsWindowOrder ExportRoundsWindowPositions ExportRoundsWindowGoodTables
 ExportRoundsDeclarations ExportRoundsDeclarationSpec ExportRoundsAllOK ExportRoundsGoodSerial.
Import ListNotations ScanTypes ExportRoundsCounters ExportRoundsCounterOrder ExportRoundsGood ExportRoundsSelector ExportRoundsWindowInvariant.
Unset Implicit Arguments.
Module ExportRoundsWindowDeclarations.
Theorem start defaults width P bs W c:WinInv defaults width P bs W->c<=length bs->
 ExportRoundsWindow.start W c=ctr(ExportRoundsChunkOffsets.winCtx width P(ExportRoundsWindow.c0 W)bs)(ExportRoundsChunkOffsets.chunkOff width bs c).
Proof.
 intros Inv Bound;pose proof(ExportRoundsWindowStarts.starts defaults width P bs W Name Names Inv c Bound)as N;
 pose proof(ExportRoundsWindowStarts.starts defaults width P bs W Level Levels Inv c Bound)as L;
 pose proof(ExportRoundsWindowStarts.starts defaults width P bs W Expr Expressions Inv c Bound)as E.
 cbn[ExportRoundsLaterContext.segment table atTable]in N,L,E;unfold ExportRoundsWindow.start;rewrite N,L,E.
 destruct(ctr(ExportRoundsChunkOffsets.winCtx width P(ExportRoundsWindow.c0 W)bs)(ExportRoundsChunkOffsets.chunkOff width bs c));reflexivity.
Qed.
Theorem bound defaults width P bs W p:WinInv defaults width P bs W->p<=length(ExportRoundsChunkOffsets.chunkRecs width bs)->
 Le(ctr(ExportRoundsChunkOffsets.winCtx width P(ExportRoundsWindow.c0 W)bs)p)(ExportRoundsWindow.cEnd W).
Proof.
 intros Inv Bound;pose proof(ExportRoundsWindowOrder.increasing defaults width P bs W Inv)as Inc.
 rewrite(ExportRoundsWindowLimits.cEnd defaults width P bs W Inv).
 assert(All:forall t,atTable(ctr(ExportRoundsChunkOffsets.winCtx width P(ExportRoundsWindow.c0 W)bs)p)t<=
 atTable(stepAll(ExportRoundsWindow.c0 W)(ExportRoundsChunkOffsets.chunkRecs width bs))t).
 {intro t;pose proof(ExportRoundsCounterOrder.monotone _ _ Inc p(length(ExportRoundsChunkOffsets.chunkRecs width bs))Bound t)as Low.
  unfold ctrAt in Low;rewrite firstn_all in Low;exact Low. }
 exact(conj(All N)(conj(All L)(All E))).
Qed.
Theorem chunk defaults width P bs W P' c b ds:WinInv defaults width P bs W->nth_error bs c=Some b->
 ExportRoundsWindowGoodTables.View P W P'->ExportRoundsDeclarations.chunkDecls P W c(ExportRoundsChunkOffsets.recsOf width b)=Some ds->
 ds=ExportRoundsAllOK.declsAlong(ExportRoundsPages.tabs P')
 (ctr(ExportRoundsChunkOffsets.winCtx width P(ExportRoundsWindow.c0 W)bs)(ExportRoundsChunkOffsets.chunkOff width bs c))(ExportRoundsChunkOffsets.recsOf width b)[]/\
 forall q d,nth_error(ExportRoundsChunkOffsets.recsOf width b)q=Some(LRDecl d)->
 exists value,ExportC.declOf(cutLk(ExportRoundsPages.tabs P')
 (ctr(ExportRoundsChunkOffsets.winCtx width P(ExportRoundsWindow.c0 W)bs)(ExportRoundsChunkOffsets.chunkOff width bs c+q)))d=inr value.
Proof.
 intros Inv Found View Run;unfold ExportRoundsDeclarations.chunkDecls,ExportRoundsDeclarations.go in Run;cbn[skipn]in Run.
 assert(Inside:c<length bs)by(apply nth_error_Some;rewrite Found;discriminate).
 rewrite(start defaults width P bs W c Inv ltac:(lia))in Run.
 pose proof(ExportRoundsChunkOffsets.embedded width P(ExportRoundsWindow.c0 W)bs c b Found)as Embed.
 assert(End:Le(stepAll(ctr(ExportRoundsChunkOffsets.winCtx width P(ExportRoundsWindow.c0 W)bs)(ExportRoundsChunkOffsets.chunkOff width bs c))(ExportRoundsChunkOffsets.recsOf width b))(ExportRoundsWindow.cEnd W)).
 {pose proof(ExportRoundsEmbedding.counter _ _ _ _ _ (length(ExportRoundsChunkOffsets.recsOf width b))Embed(Nat.le_refl _))as Equal.
  rewrite firstn_all in Equal;rewrite<-Equal;apply bound with(defaults:=defaults)(width:=width)(P:=P)(bs:=bs);[exact Inv|exact(proj1(proj2(proj2 Embed)))]. }
 destruct(ExportRoundsDeclarationSpec.run P W P' _ _ []ds View(ExportRoundsWindowOrder.chunk_inc defaults width P bs W c b Inv Found)End Run)as[Output All].
 split;[exact Output|intros q d Record].
 rewrite(ExportRoundsEmbedding.counter _ _ _ _ _ q Embed ltac:(assert(q<length(ExportRoundsChunkOffsets.recsOf width b))by(apply nth_error_Some;rewrite Record;discriminate);lia)).
 exact(ExportRoundsDeclarationSpec.at_record _ _ _ q d All Record).
Qed.
Theorem all defaults width P bs W P':WinInv defaults width P bs W->ExportRoundsWindowGoodTables.View P W P'->
 (forall c b,nth_error bs c=Some b->exists ds,ExportRoundsDeclarations.chunkDecls P W c(ExportRoundsChunkOffsets.recsOf width b)=Some ds)->
 ExportRoundsGoodSerial.DeclsOK(ExportRoundsChunkOffsets.winCtx width P(ExportRoundsWindow.c0 W)bs)(ExportRoundsPages.tabs P').
Proof.
 intros Inv View Success p d Record;destruct(ExportRoundsWindowPositions.record width bs p(LRDecl d)Record)as[c[b[q[Found[Local Position]]]]].
 destruct(Success c b Found)as[ds Run];rewrite Position;exact(proj2(chunk defaults width P bs W P' c b ds Inv Found View Run)q d Local).
Qed.
End ExportRoundsWindowDeclarations.
Print Assumptions ExportRoundsWindowDeclarations.all.
