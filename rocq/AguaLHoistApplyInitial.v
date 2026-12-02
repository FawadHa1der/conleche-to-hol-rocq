(** Four actual allocation invocations and the two original zero invocations
    establish the bucket representation consumed by the actual bucket loop. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLIwAlloc AguaLAllocationFrame
 AguaLHoistTargetArray AguaLHoistZero AguaLHoistZeroFrame AguaLHoistBucketState
 AguaLHoistApplyAllocate AguaLHoistApplyZero.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLIwAlloc AguaLAllocationFrame
 AguaLHoistTargetArray AguaLHoistZero AguaLHoistZeroFrame AguaLHoistBucketState.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistApplyInitial.
Local Opaque U W add.
Theorem invocation p fuel allocName zeroName s first second third allocated zeroHead cleared
 target total heads tails next out targets:
 lookup p allocName=Some exactIwAlloc->lookup p zeroName=Some(exactHoistZero zeroName)->
 U target+U total<=U(frontier(heap s))->U total=Z.of_nat(List.length targets)->TargetArray(heap s)target targets->
 invoke p(exec p fuel)allocName[total]s=Ok([heads],first)->
 invoke p(exec p fuel)allocName[total](setLoc first 3 heads)=Ok([tails],second)->
 invoke p(exec p fuel)allocName[total](setLoc second 4 tails)=Ok([next],third)->
 invoke p(exec p fuel)allocName[total](setLoc third 5 next)=Ok([out],allocated)->
 invoke p(exec p fuel)zeroName[heads;total;W 0](setLoc allocated 6 out)=Ok([W 0],zeroHead)->
 invoke p(exec p fuel)zeroName[next;total;W 0](setLoc zeroHead 7(W 0))=Ok([W 0],cleared)->
 BucketState(heap cleared)target heads tails next total targets 0/\
 U out=U next+U total/\U out+U total<wordModulus/\
 U out+U total<=Z.of_nat(List.length(words(heap cleared)(tier0 200)))/\
 AllocationFrame(heap s)(heap allocated).
Proof.
 intros Alloc Zero Owned Count Targets First Second Third Fourth HeadZero NextZero.
 destruct(AguaLHoistApplyAllocate.invocation p fuel allocName s total heads first Alloc First)as[H HL].
 destruct(AguaLHoistApplyAllocate.invocation p fuel allocName(setLoc first 3 heads)total tails second Alloc Second)as[T TL].
 destruct(AguaLHoistApplyAllocate.invocation p fuel allocName(setLoc second 4 tails)total next third Alloc Third)as[N NL].
 destruct(AguaLHoistApplyAllocate.invocation p fuel allocName(setLoc third 5 next)total out allocated Alloc Fourth)as[O OL].
 cbn[heap setLoc]in T,N,O.
 destruct(AguaLHoistApplyAllocate.four(heap s)(heap first)(heap second)(heap third)(heap allocated)
  target total heads tails next out targets Owned Targets H T N O)
  as[Geometry[NextOut[Small[Room[Space[Preserved Frame]]]]]].
 destruct(hoist_zero_execution p fuel zeroName heads total(W 0)(setLoc allocated 6 out)[W 0]zeroHead Zero HeadZero)
  as[HeadValues HeadFinal].
 destruct(hoist_zero_execution p fuel zeroName next total(W 0)(setLoc zeroHead 7(W 0))[W 0]cleared Zero NextZero)
  as[NextValues NextFinal].
 assert(Length:Z.to_nat(U total-U(W 0))=List.length targets).
 { change(U(W 0))with 0;rewrite Count,Z.sub_0_r,Nat2Z.id;reflexivity. }
 assert(Heap:heap cleared=AguaLHoistApplyZero.cleared(heap allocated)heads next(List.length targets)).
 { rewrite NextFinal,HeadFinal;cbn[heap setLoc];rewrite Length;reflexivity. }
 split.
 - rewrite Heap;exact(AguaLHoistApplyZero.initial(heap allocated)target heads tails next total targets Geometry Count Preserved).
 - split;[exact NextOut|split;[exact Small|split;[|exact Frame]]].
   rewrite Heap;unfold AguaLHoistApplyZero.cleared;rewrite !hoist_zero_sizes;exact Room.
Qed.
End AguaLHoistApplyInitial.
Print Assumptions AguaLHoistApplyInitial.invocation.
