(** Bucket construction and actual emission preserve the original order
    vector and emit precisely the source permutation of its original handles. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia Sorting.Permutation.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory SourceHoistSort SourceHoistTargetBounds
 AguaLHoistBucketGeometry AguaLHoistBucketState AguaLHoistBucketLoop AguaLHoistBucketSource
 AguaLHoistBucketPrefixFrame AguaLHoistEmissionFrame AguaLHoistCopyRows AguaLHoistEmitLoop
 AguaLHoistEmitSource AguaLHoistFrame AguaLPinVectorWrites.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLHoistBucketGeometry AguaLHoistBucketState
 AguaLHoistBucketLoop AguaLHoistEmissionFrame AguaLHoistEmitLoop AguaLHoistFrame AguaLPinVectorWrites.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistApplyOutput.
Local Opaque U W add readWord set64.
Theorem rows_before heads before after order positions size:
 Before heads before after->U order+Z.of_nat size<=U heads->
 Forall(fun position=>(position<size)%nat)positions->
 AguaLHoistCopyRows.rows after order positions=AguaLHoistCopyRows.rows before order positions.
Proof.
 intros Frame Owned Bounds;unfold AguaLHoistCopyRows.rows;apply map_ext_in;intros position Member.
 apply Frame;apply(input_address order heads size position Owned).
 rewrite Forall_forall in Bounds;exact(Bounds position Member).
Qed.
Theorem trace before cleared bucketed final order target total heads tails next out targets:
 BucketState cleared target heads tails next total targets 0->
 SourceHoistTargetBounds.TargetBelow(List.length targets)targets->
 Capacity cleared out(List.length targets)->
 U order+U total<=U heads->U next+U total<=U out->
 Before heads before cleared->HoistFrame before cleared->
 BucketRun target total heads tails next(W 0)cleared bucketed->
 EmitRun order total target heads next out(W 0)(W 0)bucketed final->
 Writes out 0(AguaLHoistCopyRows.rows before order(SourceHoistSort.order targets(List.length targets)))bucketed final/\
 HoistFrame before final.
Proof.
 intros Initial Bounds Capacity OrderOwned NextOut Prefix First Bucket Emit.
 pose proof(state_count _ _ _ _ _ _ _ _ Initial)as Count.
 pose proof(AguaLHoistBucketSource.trace target total heads tails next(W 0)cleared bucketed Bucket targets 0
  ltac:(rewrite U_W;reflexivity)Initial Bounds)as Complete.
 pose proof(AguaLHoistBucketSource.frame target total heads tails next(W 0)cleared bucketed Bucket)as BucketFrame.
 pose proof(AguaLHoistBucketPrefixFrame.trace target total heads tails next(W 0)cleared bucketed Bucket targets 0
  ltac:(rewrite U_W;reflexivity)Initial Bounds)as BucketPrefix.
 assert(CapacityAfter:AguaLHoistEmissionFrame.Capacity bucketed out(List.length targets)).
 { destruct Capacity as[Small Room];split;[exact Small|rewrite(hoist_frame_sizes _ _ BucketFrame);exact Room]. }
 assert(OrderOut:U order+U total<=U out).
 { pose proof(state_geometry _ _ _ _ _ _ _ _ Initial)as[TH HT TN Small Room];pose proof(U_range total);lia. }
 pose proof(AguaLHoistEmitSource.source_order order total target heads tails next out targets bucketed final
  Complete Bounds CapacityAfter OrderOut NextOut Emit)as Written.
 assert(Retained:Before heads before bucketed).
 { intros query Earlier;rewrite(BucketPrefix query Earlier);exact(Prefix query Earlier). }
 assert(SourceBounds:Forall(fun position=>(position<List.length targets)%nat)(SourceHoistSort.order targets(List.length targets))).
 { apply Forall_forall;intros position Member.
   assert(In position(seq 0(List.length targets))).
   { eapply Permutation_in;[apply SourceHoistSort.order_permutation|exact Member]. }
   apply in_seq in H;lia. }
 rewrite(rows_before heads before bucketed order(SourceHoistSort.order targets(List.length targets))
  (List.length targets)Retained ltac:(rewrite <-Count;exact OrderOwned)SourceBounds)in Written.
 split;[exact Written|].
 eapply(AguaLHoistFrame.trans before cleared final);[exact First|].
 eapply(AguaLHoistFrame.trans cleared bucketed final);[exact BucketFrame|].
 exact(AguaLPinVectorWrites.frame out 0 _ bucketed final Written).
Qed.
End AguaLHoistApplyOutput.
Print Assumptions AguaLHoistApplyOutput.trace.
