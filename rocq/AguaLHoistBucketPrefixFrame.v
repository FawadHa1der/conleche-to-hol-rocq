(** Bucket construction preserves every workspace word preceding the head
    vector, including the original input order. Pointer bounds come from
    the exact source-prefix bucket state, including the previous tail. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPrepFrontWriteMeaning
 SourceHoistTargetBounds SourceHoistBuckets SourceHoistBucketPrefix AguaLHoistSourceIndex AguaLHoistIndexWords
 AguaLHoistBucketMemory AguaLHoistBucketGeometry AguaLHoistBucketWrite AguaLHoistBucketState AguaLHoistBucketLoop
 AguaLHoistBucketSource AguaLHoistFrame AguaLHoistEmissionFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLPrepFrontWriteMeaning AguaLHoistSourceIndex AguaLHoistIndexWords
 AguaLHoistBucketMemory AguaLHoistBucketGeometry AguaLHoistBucketState AguaLHoistBucketLoop AguaLHoistEmissionFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistBucketPrefixFrame.
Local Opaque U W add readWord set64.
Theorem put_before m base total position value query:U base+U total<wordModulus->Z.of_nat position<U total->U query<U base->
 readWord(AguaLHoistBucketWrite.put m base position value)(tier0 200)query=readWord m(tier0 200)query.
Proof.
 intros Small Inside Earlier;unfold AguaLHoistBucketWrite.put;apply read_word_set64_index;intro Same;apply(f_equal U)in Same.
 rewrite(preparation_address base(W(Z.of_nat position))total Small)in Same by(rewrite(index_value total position Inside);exact Inside).
 rewrite(index_value total position Inside)in Same;lia.
Qed.
Theorem one m target heads tails next total targets processed:
 BucketState m target heads tails next total targets processed->(processed<List.length targets)%nat->
 SourceHoistTargetBounds.TargetBelow(List.length targets)targets->
 Before heads m(bucketMemory m target heads tails next(W(Z.of_nat processed))).
Proof.
 intros[Geometry Count Prefix Targets Heads Tails Links] Inside Bound query Earlier.
 destruct(all_slices m target heads tails next total Geometry)as[TargetSlice[HeadSlice[TailSlice NextSlice]]].
 destruct Geometry as[TH HT TN Small Room].
 destruct(nth_error targets processed)as[[position|]|]eqn:Found;[| |apply nth_error_None in Found;lia].
 - assert(Position:(position<List.length targets)%nat).
   { pose proof(SourceHoistBuckets.bounded_read(List.length targets)targets Bound processed)as Limit.
     rewrite(nth_error_nth targets processed None Found)in Limit;exact Limit. }
   assert(TargetRead:readWord m(tier0 200)(add target(W(Z.of_nat processed)))=indexWord position).
   { exact(target_read m target targets processed(Some position)Targets Found). }
   assert(Nonzero:eqb(indexWord position)(W 0)=false).
   { apply(encoded_nonzero(List.length targets)position Position);rewrite <-Count;exact(proj2(U_range total)). }
   unfold bucketMemory;rewrite TargetRead,Nonzero.
   destruct(SourceHoistBuckets.bucket targets processed position)as[|first rest]eqn:Bucket.
   + assert(Head:readWord m(tier0 200)(add heads(W(Z.of_nat position)))=W 0).
     { pose proof(Heads position Position)as Read;unfold SourceHoistBucketPrefix.head in Read;rewrite Bucket in Read;exact Read. }
     rewrite(AguaLHoistBucketWrite.empty_shape m heads tails next processed position Head).
     rewrite(put_before _ tails total position _ query(proj1 TailSlice)ltac:(lia)ltac:(pose proof(U_range total);lia)).
     exact(put_before m heads total position _ query(proj1 HeadSlice)ltac:(lia)Earlier).
   + assert(First:(first<List.length targets)%nat).
     { assert(Member:In first(SourceHoistBuckets.bucket targets processed position))by(rewrite Bucket;left;reflexivity).
       apply SourceHoistBuckets.bucket_members in Member;lia. }
     assert(Head:readWord m(tier0 200)(add heads(W(Z.of_nat position)))=indexWord first).
     { pose proof(Heads position Position)as Read;unfold SourceHoistBucketPrefix.head in Read;rewrite Bucket in Read;exact Read. }
     assert(HeadNonzero:eqb(readWord m(tier0 200)(add heads(W(Z.of_nat position))))(W 0)=false).
     { rewrite Head;apply(encoded_nonzero(List.length targets)first First);rewrite <-Count;exact(proj2(U_range total)). }
     assert(Last:SourceHoistBucketPrefix.tail targets processed position=Some(last(first::rest)0%nat)).
     { unfold SourceHoistBucketPrefix.tail;rewrite Bucket;reflexivity. }
     pose proof(Tails position(last(first::rest)0%nat)Position Last)as Tail.
     assert(Previous:(last(first::rest)0%nat<List.length targets)%nat).
     { destruct(SourceHoistBucketPrefix.tail_meaning targets processed position(last(first::rest)0%nat)Last)as[Member Label].
       apply SourceHoistBuckets.bucket_members in Member;lia. }
     rewrite(AguaLHoistBucketWrite.nonempty_shape m heads tails next processed position(last(first::rest)0%nat)HeadNonzero Tail).
     rewrite(put_before _ tails total position _ query(proj1 TailSlice)ltac:(lia)ltac:(pose proof(U_range total);lia)).
     apply(put_before m next total(last(first::rest)0%nat)_ query(proj1 NextSlice));pose proof(U_range total);lia.
 - unfold bucketMemory;rewrite(target_read m target targets processed None Targets Found);cbn[pointer];rewrite X64Words.eqb_refl;reflexivity.
Qed.
Theorem trace target total heads tails next index before after:
 BucketRun target total heads tails next index before after->forall targets processed,
 U index=Z.of_nat processed->BucketState before target heads tails next total targets processed->
 SourceHoistTargetBounds.TargetBelow(List.length targets)targets->Before heads before after.
Proof.
 intro Run;induction Run as[index m Done|index before after Active Rest IH];intros targets processed Index State Bound.
 - unfold Before;intros query Earlier;reflexivity.
 - pose proof(state_count _ _ _ _ _ _ _ _ State)as Count.
   assert(Inside:(processed<List.length targets)%nat)by lia.
   assert(IndexWord:index=W(Z.of_nat processed)).
   { apply U_injective;rewrite U_W,<-Index,Z.mod_small by apply U_range;reflexivity. }
   assert(NewState:BucketState(bucketMemory before target heads tails next index)target heads tails next total targets(Datatypes.S processed)).
   { rewrite IndexWord;exact(AguaLHoistBucketSource.one before target heads tails next total targets processed State Inside Bound). }
   assert(NextIndex:U(add index(W 1))=Z.of_nat(Datatypes.S processed)).
   { rewrite(position_word index processed Index);apply(encoded_unsigned(List.length targets)processed Inside).
     rewrite <-Count;exact(proj2(U_range total)). }
   pose proof(IH targets(Datatypes.S processed)NextIndex NewState Bound)as Later.
   intros query Earlier;rewrite(Later query Earlier),IndexWord.
   exact(one before target heads tails next total targets processed State Inside Bound query Earlier).
Qed.
Theorem arrays target total heads tails next index before after array:
 BucketRun target total heads tails next index before after->array<>tier0 200->words after array=words before array.
Proof.
 intros Run Other;induction Run;[reflexivity|rewrite IHRun;apply AguaLHoistBucketMemory.arrays;exact Other].
Qed.
Theorem sizes target total heads tails next index before after array:
 BucketRun target total heads tails next index before after->List.length(words after array)=List.length(words before array).
Proof.
 intro Run;exact(AguaLHoistFrame.hoist_frame_sizes before after
  (AguaLHoistBucketSource.frame target total heads tails next index before after Run)array).
Qed.
End AguaLHoistBucketPrefixFrame.
Print Assumptions AguaLHoistBucketPrefixFrame.trace.
