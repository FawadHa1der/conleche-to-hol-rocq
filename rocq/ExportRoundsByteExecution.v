(** Completed window scanning executes the actual serialChunks fold on the
    same byte buffers, preserving its exact state and counters. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Frontend ExportFastDriver ExportStreamScan ExportSerialChunks ExportRoundsChunkOffsets ExportRoundsByteWindow.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsByteExecution.
Theorem run width bs:forall st number total next lineNo,
 (forall b,In b bs->ExportRoundsByteWindow.scanEnds b(ExportStreamScan.scanChunk width b)=true)->
 total+ExportRoundsByteWindow.byteSize bs<width->
 ExportStreamScan.applyList st(ExportRoundsChunkOffsets.chunkRecs width bs)number=inr(next,lineNo)->
 ExportSerialChunks.run width st[]number total bs=inr(next,[],lineNo,total+ExportRoundsByteWindow.byteSize bs).
Proof.
 induction bs as[|b bs IH];intros st number total next lineNo Ends Size Run.
 - inversion Run;subst;rewrite Nat.add_0_r;reflexivity.
 - change(ExportStreamScan.applyList st(ExportRoundsChunkOffsets.recsOf width b++ExportRoundsChunkOffsets.chunkRecs width bs)number=inr(next,lineNo))in Run.
   rewrite ExportStreamScan.apply_append in Run.
   destruct(ExportStreamScan.applyList st(ExportRoundsChunkOffsets.recsOf width b)number)as[err|[mid n]]eqn:First;[discriminate|].
   assert(Step:ExportFastDriver.chunkStep width st[]number total b=inr(mid,[],n,total+length b)).
   {apply ExportRoundsByteWindow.chunk_step;[apply Ends;left;reflexivity|change(total+(length b+ExportRoundsByteWindow.byteSize bs)<width)in Size;lia|exact First]. }
   cbn[ExportSerialChunks.run];rewrite Step.
   change(ExportSerialChunks.run width mid[]n(total+length b)bs=inr(next,[],lineNo,total+(length b+ExportRoundsByteWindow.byteSize bs))).
   rewrite Nat.add_assoc;apply IH.
   + intros x InTail;apply Ends;right;exact InTail.
   + change(total+(length b+ExportRoundsByteWindow.byteSize bs)<width)in Size;lia.
   + exact Run.
Qed.
End ExportRoundsByteExecution.
Print Assumptions ExportRoundsByteExecution.run.
