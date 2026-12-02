(** An actual bucket-chain call emits exactly its source bucket's row
    handles at the source-derived cursor, preserving all remaining buckets. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory SourceHoistTargetBounds SourceHoistBuckets
 SourceHoistBucketPrefix SourceHoistBucketChain SourceHoistEmissionCursor AguaLHoistBucketState AguaLHoistChainLoop
 AguaLHoistEmissionFrame AguaLHoistChainSource AguaLHoistCopyRows AguaLHoistBucketOutputFrame AguaLPinVectorWrites.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLHoistBucketState AguaLHoistChainLoop
 AguaLHoistEmissionFrame AguaLHoistChainSource AguaLPinVectorWrites.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistChainWrites.
Local Opaque U W add readWord set64.
Theorem bucket order total target heads tails next out targets position before finalCursor after:
 BucketState before target heads tails next total targets(List.length targets)->
 SourceHoistTargetBounds.TargetBelow(List.length targets)targets->(position<List.length targets)%nat->
 Capacity before out(List.length targets)->U order+U total<=U out->U next+U total<=U out->
 ChainRun order next out(W(Z.of_nat(SourceHoistEmissionCursor.cursor targets(List.length targets)position)))
  (readWord before(tier0 200)(add heads(W(Z.of_nat position))))before finalCursor after->
 U finalCursor=Z.of_nat(SourceHoistEmissionCursor.cursor targets(List.length targets)position+
  List.length(SourceHoistBuckets.bucket targets(List.length targets)position))/\
 Writes out(SourceHoistEmissionCursor.cursor targets(List.length targets)position)
  (AguaLHoistCopyRows.rows before order(SourceHoistBuckets.bucket targets(List.length targets)position))before after/\
 BucketState after target heads tails next total targets(List.length targets).
Proof.
 intros State Bound Inside Geometry OrderSeparate NextSeparate Run.
 pose proof(state_count _ _ _ _ _ _ _ _ State)as Count.
 pose proof(state_heads _ _ _ _ _ _ _ _ State position Inside)as Head.
 pose proof(state_links _ _ _ _ _ _ _ _ State)as Next.
 assert(Room:(SourceHoistEmissionCursor.cursor targets(List.length targets)position+
  List.length(SourceHoistBuckets.bucket targets(List.length targets)position)<=List.length targets)%nat).
 { exact(SourceHoistEmissionCursor.bucket_room targets(List.length targets)position Bound Inside). }
 assert(Cursor:U(W(Z.of_nat(SourceHoistEmissionCursor.cursor targets(List.length targets)position)))=
  Z.of_nat(SourceHoistEmissionCursor.cursor targets(List.length targets)position)).
 { rewrite U_W;apply Z.mod_small;destruct Geometry as[Small Available];pose proof(U_range out);lia. }
 destruct(AguaLHoistChainSource.trace order next out
  (W(Z.of_nat(SourceHoistEmissionCursor.cursor targets(List.length targets)position)))
  (readWord before(tier0 200)(add heads(W(Z.of_nat position))))before finalCursor after Run
  (SourceHoistBucketPrefix.link targets(List.length targets))
  (SourceHoistBucketPrefix.head targets(List.length targets)position)
  (SourceHoistBuckets.bucket targets(List.length targets)position)(List.length targets)
  (SourceHoistBucketChain.exact targets(List.length targets)position)
  (SourceHoistBucketChain.member_bound targets(List.length targets)position)Geometry
  ltac:(rewrite <-Count;exact NextSeparate)ltac:(rewrite Cursor;rewrite <-Nat2Z.inj_add;lia)Head Next)
  as[Final Memory].
 assert(Written:Writes out(SourceHoistEmissionCursor.cursor targets(List.length targets)position)
  (AguaLHoistCopyRows.rows before order(SourceHoistBuckets.bucket targets(List.length targets)position))before after).
 { rewrite Memory;apply AguaLHoistCopyRows.writes with(size:=List.length targets);try assumption.
   - rewrite <-Count;exact OrderSeparate.
   - apply SourceHoistBucketChain.member_bound. }
 split;[rewrite Cursor,<-Nat2Z.inj_add in Final;exact Final|split;[exact Written|]].
 eapply AguaLHoistBucketOutputFrame.writes;[exact State|exact NextSeparate|exact Written|].
 unfold AguaLHoistCopyRows.rows;rewrite map_length;destruct Geometry as[Small Available];lia.
Qed.
End AguaLHoistChainWrites.
Print Assumptions AguaLHoistChainWrites.bucket.
