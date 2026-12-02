(** Pointwise representation of source stable buckets. Empty tails are
    intentionally unconstrained: the original allocator does not zero them. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLHoistSourceIndex AguaLHoistIndexWords
 AguaLHoistTargetArray SourceHoistBuckets SourceHoistBucketPrefix AguaLHoistBucketGeometry AguaLHoistBucketMemory.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLHoistSourceIndex AguaLHoistIndexWords AguaLHoistTargetArray.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistBucketState.
Definition pointer(slot:option nat):word:=match slot with None=>W 0|Some index=>indexWord index end.
Definition HeadCells m heads targets processed total:=forall position,(position<total)%nat->
 readWord m(tier0 200)(add heads(W(Z.of_nat position)))=pointer(SourceHoistBucketPrefix.head targets processed position).
Definition TailCells m tails targets processed total:=forall position previous,(position<total)%nat->
 SourceHoistBucketPrefix.tail targets processed position=Some previous->
 readWord m(tier0 200)(add tails(W(Z.of_nat position)))=indexWord previous.
Definition LinkCells m next targets processed total:=forall position,(position<total)%nat->
 readWord m(tier0 200)(add next(W(Z.of_nat position)))=pointer(SourceHoistBucketPrefix.link targets processed position).
Record BucketState m target heads tails next total targets processed:Prop:={
 state_geometry:AguaLHoistBucketGeometry.Workspace m target heads tails next total;
 state_count:U total=Z.of_nat(List.length targets);
 state_processed:(processed<=List.length targets)%nat;
 state_target:TargetArray m target targets;
 state_heads:HeadCells m heads targets processed(List.length targets);
 state_tails:TailCells m tails targets processed(List.length targets);
 state_links:LinkCells m next targets processed(List.length targets)
}.
Local Opaque U W add readWord.
Theorem pointer_zero slot size:
 (match slot with None=>True|Some position=>(position<size)%nat end)->Z.of_nat size<wordModulus->
 eqb(pointer slot)(W 0)=match slot with None=>true|Some _=>false end.
Proof.
 destruct slot;cbn[pointer];intros Inside Size;[apply(encoded_nonzero size n Inside Size)|apply X64Words.eqb_refl].
Qed.
Theorem target_read m base targets position slot:TargetArray m base targets->nth_error targets position=Some slot->
 readWord m(tier0 200)(add base(W(Z.of_nat position)))=pointer slot.
Proof.
 intros Cells Found;pose proof(Cells position slot Found)as Read;apply U_injective.
 destruct slot;unfold pointer,indexWord;cbn[targetCode]in Read;rewrite U_W,<-Read;rewrite Z.mod_small by apply U_range;reflexivity.
Qed.
Theorem initial m target heads tails next total targets:
 AguaLHoistBucketGeometry.Workspace m target heads tails next total->
 U total=Z.of_nat(List.length targets)->TargetArray m target targets->
 (forall position,(position<List.length targets)%nat->readWord m(tier0 200)(add heads(W(Z.of_nat position)))=W 0)->
 (forall position,(position<List.length targets)%nat->readWord m(tier0 200)(add next(W(Z.of_nat position)))=W 0)->
 BucketState m target heads tails next total targets 0.
Proof.
 intros Geometry Count Targets Heads Links;constructor.
 - exact Geometry.
 - exact Count.
 - lia.
 - exact Targets.
 - intros position Inside;rewrite SourceHoistBucketPrefix.empty_heads;exact(Heads position Inside).
 - intros position previous Inside Empty;rewrite SourceHoistBucketPrefix.empty_tails in Empty;discriminate.
 - intros position Inside;rewrite SourceHoistBucketPrefix.empty_links;exact(Links position Inside).
Qed.
Theorem unmoved_step m target heads tails next total targets processed:
 BucketState m target heads tails next total targets processed->
 (processed<List.length targets)%nat->nth_error targets processed=Some None->
 BucketState(AguaLHoistBucketMemory.bucketMemory m target heads tails next(W(Z.of_nat processed)))
  target heads tails next total targets(Datatypes.S processed).
Proof.
 intros[Geometry Count Prefix Targets Heads Tails Links] Inside Found.
 unfold AguaLHoistBucketMemory.bucketMemory;rewrite(target_read m target targets processed None Targets Found).
 cbn[pointer];rewrite X64Words.eqb_refl.
 assert(Read:nth processed targets None=None)by exact(nth_error_nth targets processed None Found).
 destruct(SourceHoistBucketPrefix.unmoved targets processed Read)as[SameHeads[SameTails SameLinks]].
 constructor.
 - exact Geometry.
 - exact Count.
 - lia.
 - exact Targets.
 - intros position Position;rewrite SameHeads;exact(Heads position Position).
 - intros position previous Position Old;rewrite SameTails in Old;exact(Tails position previous Position Old).
 - intros position Position;rewrite SameLinks;exact(Links position Position).
Qed.
End AguaLHoistBucketState.
Print Assumptions AguaLHoistBucketState.initial.
Print Assumptions AguaLHoistBucketState.unmoved_step.
