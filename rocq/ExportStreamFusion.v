(** Scanning a chunk once and applying its records later has exactly the
    fused driver's result, including earlier reconstruction-error priority. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Frontend ScanTypes ScanCursorResult ScanFastLine ScanFastNewline ExportLocated ExportFastDriver ExportFailureObservation ExportStreamScan.
Import ListNotations ScanTypes ScanCursorResult ExportStreamScan.
Unset Implicit Arguments.
Module ExportStreamFusion.
Theorem fuel fuel:forall width b i acc st number,
 ExportFailureObservation.result(applyScanned st(scanFuel width fuel b i acc)number)=
 ExportFailureObservation.result(match applyList st acc number with
 |inl reason=>inl reason|inr(next,n)=>ExportFastDriver.feedFuel width fuel next b i n end).
Proof.
 induction fuel as[|fuel IH];intros width b i acc st number.
 - cbn[scanFuel];unfold applyScanned;cbn[records stop];destruct(applyList st acc number)as[reason|[next n]];reflexivity.
 - cbn[scanFuel];destruct(i<?length b)eqn:Inside.
   + destruct(ScanFastLine.scanLineFwd width b i)as[record j|tag position]eqn:Scanned.
     * destruct(j=?0)eqn:Zero.
       -- unfold applyScanned;cbn[records stop];destruct(applyList st acc number)as[reason|[next n]];[reflexivity|].
          cbn[ExportFastDriver.feedFuel];rewrite Inside,Scanned,Zero;reflexivity.
       -- destruct(i<?j)eqn:Advance.
          ++ rewrite IH,apply_append;cbn[applyList].
             destruct(applyList st acc number)as[reason|[next n]];[reflexivity|].
             cbn[ExportFastDriver.feedFuel];rewrite Inside,Scanned,Zero.
             destruct(ExportFastDriver.applyRecord next(S n)record)as[reason|next'];[reflexivity|].
             rewrite Advance;reflexivity.
          ++ unfold applyScanned;cbn[records stop];rewrite apply_append;cbn[applyList].
             destruct(applyList st acc number)as[reason|[next n]];[reflexivity|].
             cbn[ExportFastDriver.feedFuel];rewrite Inside,Scanned,Zero.
             destruct(ExportFastDriver.applyRecord next(S n)record)as[reason|next'];[reflexivity|].
             rewrite Advance;reflexivity.
     * unfold applyScanned;cbn[records stop];destruct(applyList st acc number)as[reason|[next n]];[reflexivity|].
       cbn[ExportFastDriver.feedFuel];rewrite Inside,Scanned;destruct(ScanFastNewline.newlineFrom width b i);reflexivity.
   + unfold applyScanned;cbn[records stop];destruct(applyList st acc number)as[reason|[next n]];[reflexivity|].
     cbn[ExportFastDriver.feedFuel];rewrite Inside;reflexivity.
Qed.
Theorem scan_chunk width st b number:
 ExportFailureObservation.result(applyScanned st(scanChunk width b)number)=
 ExportFailureObservation.result(ExportFastDriver.feedChunk width st b 0 number).
Proof. unfold scanChunk,scanChunkGo,ExportFastDriver.feedChunk;rewrite fuel;reflexivity. Qed.
End ExportStreamFusion.
Print Assumptions ExportStreamFusion.scan_chunk.
