(** The original final allocation covers the whole output. Its frontier is
    unchanged by both zero loops, bucket construction and actual emission. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLAllocationFrame AguaLHoistZero AguaLHoistZeroPreserve
 AguaLHoistApplyAllocate AguaLHoistBucketLoop AguaLHoistBucketPrefixFrame AguaLHoistEmitLoop AguaLHoistEmissionArrays.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLAllocationFrame AguaLHoistZero AguaLHoistApplyAllocate
 AguaLHoistBucketLoop AguaLHoistEmitLoop.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistApplyTop.
Local Opaque U W add.
Theorem after_zero p fuel zeroName allocated zeroHead cleared heads next total out:
 lookup p zeroName=Some(exactHoistZero zeroName)->
 invoke p(exec p fuel)zeroName[heads;total;W 0](setLoc allocated 6 out)=Ok([W 0],zeroHead)->
 invoke p(exec p fuel)zeroName[next;total;W 0](setLoc zeroHead 7(W 0))=Ok([W 0],cleared)->
 frontier(heap cleared)=frontier(heap allocated).
Proof.
 intros Lookup HeadZero NextZero.
 destruct(hoist_zero_execution p fuel zeroName heads total(W 0)(setLoc allocated 6 out)[W 0]zeroHead Lookup HeadZero)as[_ HeadFinal].
 destruct(hoist_zero_execution p fuel zeroName next total(W 0)(setLoc zeroHead 7(W 0))[W 0]cleared Lookup NextZero)as[_ NextFinal].
 rewrite NextFinal,HeadFinal;cbn[heap setLoc];unfold frontier;rewrite !AguaLHoistZeroPreserve.control;reflexivity.
Qed.
Theorem stages p fuel zeroName third allocated zeroHead cleared bucketed final
 order target heads tails next total out:
 lookup p zeroName=Some(exactHoistZero zeroName)->Reserved(heap third)total out(heap allocated)->
 invoke p(exec p fuel)zeroName[heads;total;W 0](setLoc allocated 6 out)=Ok([W 0],zeroHead)->
 invoke p(exec p fuel)zeroName[next;total;W 0](setLoc zeroHead 7(W 0))=Ok([W 0],cleared)->
 BucketRun target total heads tails next(W 0)(heap cleared)(heap bucketed)->
 EmitRun order total target heads next out(W 0)(W 0)(heap bucketed)(heap final)->
 U(frontier(heap final))=U out+U total.
Proof.
 intros Lookup Allocation HeadZero NextZero Bucket Emit.
 assert(Last:frontier(heap final)=frontier(heap bucketed)).
 { unfold frontier,readWord;rewrite(AguaLHoistEmissionArrays.emit order total target heads next out(W 0)(W 0)
    (heap bucketed)(heap final)(tier0 1)Emit ltac:(discriminate));reflexivity. }
 assert(Middle:frontier(heap bucketed)=frontier(heap cleared)).
 { unfold frontier,readWord;rewrite(AguaLHoistBucketPrefixFrame.arrays target total heads tails next(W 0)
    (heap cleared)(heap bucketed)(tier0 1)Bucket ltac:(discriminate));reflexivity. }
 rewrite Last,Middle,(after_zero p fuel zeroName allocated zeroHead cleared heads next total out Lookup HeadZero NextZero).
 exact(reserved_frontier _ _ _ _ Allocation).
Qed.
End AguaLHoistApplyTop.
Print Assumptions AguaLHoistApplyTop.stages.
