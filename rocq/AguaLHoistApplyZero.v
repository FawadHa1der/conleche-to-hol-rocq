(** The two original zero calls establish exactly the initialized bucket
    representation, without requiring any value in the unused tail cells. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPrepFrontWriteMeaning AguaLHoistTargetArray
 AguaLHoistZero AguaLHoistZeroMemory AguaLHoistZeroFrame AguaLHoistBucketGeometry AguaLHoistBucketState.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLPrepFrontWriteMeaning AguaLHoistTargetArray
 AguaLHoistZero AguaLHoistZeroMemory AguaLHoistZeroFrame AguaLHoistBucketGeometry AguaLHoistBucketState.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistApplyZero.
Definition cleared m heads next amount:=hoistZeroMemory(hoistZeroMemory m heads(W 0)amount)next(W 0)amount.
Local Opaque U W readWord.
Theorem geometry m target heads tails next total amount:
 Workspace m target heads tails next total->Workspace(cleared m heads next amount)target heads tails next total.
Proof.
 intros[A B C D E];constructor;try assumption;unfold cleared;rewrite !hoist_zero_sizes;exact E.
Qed.
Theorem zero_cell m base total amount position:Slice m base total->U total=Z.of_nat amount->
 (position<amount)%nat->readWord(hoistZeroMemory m base(W 0)amount)(tier0 200)(add base(W(Z.of_nat position)))=W 0.
Proof.
 intros[Small Room] Amount Position.
 assert(Index:U(W(Z.of_nat position))=Z.of_nat position)by(apply(index_value total position);lia).
 assert(Address:add base(W(Z.of_nat position))=W(U base+U(W 0)+Z.of_nat position)).
 { unfold add;rewrite Index;change(U(W 0))with 0;f_equal;lia. }
 rewrite Address;apply hoist_zero_memory_written;try change(U(W 0))with 0;lia.
Qed.
Theorem before_cell m base total amount address:U base+U total<wordModulus->U total=Z.of_nat amount->U address<U base->
 readWord(hoistZeroMemory m base(W 0)amount)(tier0 200)address=readWord m(tier0 200)address.
Proof.
 intros Small Amount Before;apply hoist_zero_memory_outside;change(U(W 0))with 0;[lia|left;lia].
Qed.
Theorem initial m target heads tails next total targets:
 Workspace m target heads tails next total->U total=Z.of_nat(List.length targets)->TargetArray m target targets->
 BucketState(cleared m heads next(List.length targets))target heads tails next total targets 0.
Proof.
 intros Geometry Count Targets;destruct(all_slices m target heads tails next total Geometry)as[TSlice[HSlice[LSlice NSlice]]].
 destruct Geometry as[TH HT LN Small Room].
 assert(Geometry:Workspace m target heads tails next total)by(constructor;assumption).
 assert(TargetAddress:forall position,(position<List.length targets)%nat->
  U(add target(W(Z.of_nat position)))<U heads/\U(add target(W(Z.of_nat position)))<U next).
 { intros position Inside;rewrite(preparation_address target(W(Z.of_nat position))total(proj1 TSlice))
    by(rewrite(index_value total position)by lia;lia).
   rewrite(index_value total position)by lia;pose proof(U_range total);split;lia. }
 assert(HeadAddress:forall position,(position<List.length targets)%nat->U(add heads(W(Z.of_nat position)))<U next).
 { intros position Inside;rewrite(preparation_address heads(W(Z.of_nat position))total(proj1 HSlice))
    by(rewrite(index_value total position)by lia;lia).
   rewrite(index_value total position)by lia;pose proof(U_range total);lia. }
 apply AguaLHoistBucketState.initial.
 - apply geometry;exact Geometry.
 - exact Count.
 - intros position slot Found;assert(Inside:(position<List.length targets)%nat)by(apply nth_error_Some;rewrite Found;discriminate).
   destruct(TargetAddress position Inside)as[BeforeHeads BeforeNext];unfold cleared.
   rewrite(before_cell _ next total(List.length targets)_(proj1 NSlice)Count BeforeNext).
   rewrite(before_cell m heads total(List.length targets)_(proj1 HSlice)Count BeforeHeads);exact(Targets position slot Found).
 - intros position Inside;unfold cleared.
   rewrite(before_cell _ next total(List.length targets)_(proj1 NSlice)Count(HeadAddress position Inside)).
   exact(zero_cell m heads total(List.length targets)position HSlice Count Inside).
 - intros position Inside;unfold cleared;apply zero_cell with(total:=total);try assumption.
   destruct NSlice as[Nsmall Nroom];split;[exact Nsmall|rewrite hoist_zero_sizes;exact Nroom].
Qed.
End AguaLHoistApplyZero.
Print Assumptions AguaLHoistApplyZero.initial.
