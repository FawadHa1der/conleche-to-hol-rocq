(** The enclosing allocations leave workspace contents unchanged, and the
    original two zero loops preserve every address below the fresh heads. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLIwAlloc AguaLAllocationFrame
 AguaLHoistTargetArray AguaLHoistZero AguaLHoistZeroPreserve AguaLHoistFrame AguaLHoistBucketGeometry AguaLHoistApplyAllocate AguaLHoistApplyZero AguaLHoistEmissionFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLIwAlloc AguaLAllocationFrame AguaLHoistTargetArray
 AguaLHoistZero AguaLHoistBucketGeometry AguaLHoistEmissionFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistApplyPrefixFrame.
Local Opaque U W add set64.
Theorem zero m target heads tails next total amount:
 Workspace m target heads tails next total->U total=Z.of_nat amount->
 Before heads m(AguaLHoistApplyZero.cleared m heads next amount).
Proof.
 intros Geometry Count query Earlier.
 destruct(all_slices m target heads tails next total Geometry)as[TargetSlice[HeadSlice[TailSlice NextSlice]]].
 destruct Geometry as[TH HT TN Small Room];unfold AguaLHoistApplyZero.cleared.
 rewrite(AguaLHoistApplyZero.before_cell _ next total amount query(proj1 NextSlice)Count ltac:(pose proof(U_range total);lia)).
 exact(AguaLHoistApplyZero.before_cell m heads total amount query(proj1 HeadSlice)Count Earlier).
Qed.
Theorem allocations before h t n final target total heads tails next out targets:
 U target+U total<=U(frontier before)->TargetArray before target targets->
 AguaLHoistApplyAllocate.Reserved before total heads h->AguaLHoistApplyAllocate.Reserved h total tails t->
 AguaLHoistApplyAllocate.Reserved t total next n->AguaLHoistApplyAllocate.Reserved n total out final->
 U total=Z.of_nat(List.length targets)->
 Before heads before(AguaLHoistApplyZero.cleared final heads next(List.length targets)).
Proof.
 intros Owned Targets H T N O Count.
 destruct(AguaLHoistApplyAllocate.four before h t n final target total heads tails next out targets Owned Targets H T N O)
  as[Geometry[NextOut[Small[Room[Space[Preserved Frame]]]]]].
 intros query Earlier;rewrite(zero final target heads tails next total(List.length targets)Geometry Count query Earlier).
 unfold readWord;rewrite Space;reflexivity.
Qed.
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
 Before heads(heap s)(heap cleared)/\AguaLHoistFrame.HoistFrame(heap s)(heap cleared).
Proof.
 intros Alloc Zero Owned Count Targets First Second Third Fourth HeadZero NextZero.
 destruct(AguaLHoistApplyAllocate.invocation p fuel allocName s total heads first Alloc First)as[H HL].
 destruct(AguaLHoistApplyAllocate.invocation p fuel allocName(setLoc first 3 heads)total tails second Alloc Second)as[T TL].
 destruct(AguaLHoistApplyAllocate.invocation p fuel allocName(setLoc second 4 tails)total next third Alloc Third)as[N NL].
 destruct(AguaLHoistApplyAllocate.invocation p fuel allocName(setLoc third 5 next)total out allocated Alloc Fourth)as[O OL].
 cbn[heap setLoc]in T,N,O.
 destruct(hoist_zero_execution p fuel zeroName heads total(W 0)(setLoc allocated 6 out)[W 0]zeroHead Zero HeadZero)
  as[HeadValues HeadFinal].
 destruct(hoist_zero_execution p fuel zeroName next total(W 0)(setLoc zeroHead 7(W 0))[W 0]cleared Zero NextZero)
  as[NextValues NextFinal].
 assert(Length:Z.to_nat(U total-U(W 0))=List.length targets).
 { change(U(W 0))with 0;rewrite Count,Z.sub_0_r,Nat2Z.id;reflexivity. }
 rewrite NextFinal,HeadFinal;cbn[heap setLoc];rewrite Length.
 split.
 - exact(allocations(heap s)(heap first)(heap second)(heap third)(heap allocated)target total heads tails next out targets Owned Targets H T N O Count).
 - eapply AguaLHoistFrame.trans;[exact(allocation_hoist _ _(AguaLHoistApplyAllocate.reserved_frame _ _ _ _ H))|].
   eapply AguaLHoistFrame.trans;[exact(allocation_hoist _ _(AguaLHoistApplyAllocate.reserved_frame _ _ _ _ T))|].
   eapply AguaLHoistFrame.trans;[exact(allocation_hoist _ _(AguaLHoistApplyAllocate.reserved_frame _ _ _ _ N))|].
   eapply AguaLHoistFrame.trans;[exact(allocation_hoist _ _(AguaLHoistApplyAllocate.reserved_frame _ _ _ _ O))|].
   eapply(AguaLHoistFrame.trans(heap allocated)(hoistZeroMemory(heap allocated)heads(W 0)(List.length targets))_);
    apply AguaLHoistZeroPreserve.frame.
Qed.
End AguaLHoistApplyPrefixFrame.
Print Assumptions AguaLHoistApplyPrefixFrame.invocation.
