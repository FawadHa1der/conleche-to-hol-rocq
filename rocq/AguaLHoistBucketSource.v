(** Every actual bucket row advances the exact source-prefix representation;
    the resulting recursive trace therefore builds all source buckets. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLHoistSourceIndex AguaLHoistIndexWords
 SourceHoistBuckets SourceHoistTargetBounds AguaLHoistBucketMemory AguaLHoistBucketState
 AguaLHoistBucketEmpty AguaLHoistBucketNonempty AguaLHoistBucketLoop AguaLHoistFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLHoistSourceIndex AguaLHoistIndexWords
 AguaLHoistBucketMemory AguaLHoistBucketState AguaLHoistBucketLoop.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistBucketSource.
Local Opaque U W add readWord bucketMemory.
Theorem one m target heads tails next total targets processed:
 BucketState m target heads tails next total targets processed->
 (processed<List.length targets)%nat->SourceHoistTargetBounds.TargetBelow(List.length targets)targets->
 BucketState(bucketMemory m target heads tails next(W(Z.of_nat processed)))
  target heads tails next total targets(Datatypes.S processed).
Proof.
 intros State Inside Bound;destruct(nth_error targets processed)as[[position|]|]eqn:Found.
 - assert(Position:(position<List.length targets)%nat).
   { pose proof(SourceHoistBuckets.bounded_read(List.length targets)targets Bound processed)as Limit.
     rewrite(nth_error_nth targets processed None Found)in Limit;exact Limit. }
   destruct(SourceHoistBuckets.bucket targets processed position)as[|first rest]eqn:Bucket.
   + exact(AguaLHoistBucketEmpty.step m target heads tails next total targets processed position State Inside Position Found Bucket).
   + exact(AguaLHoistBucketNonempty.step m target heads tails next total targets processed position first rest State Inside Position Found Bucket).
 - exact(unmoved_step m target heads tails next total targets processed State Inside Found).
 - apply nth_error_None in Found;lia.
Qed.
Theorem trace target total heads tails next index before after:
 BucketRun target total heads tails next index before after->forall targets processed,
 U index=Z.of_nat processed->BucketState before target heads tails next total targets processed->
 SourceHoistTargetBounds.TargetBelow(List.length targets)targets->
 BucketState after target heads tails next total targets(List.length targets).
Proof.
 intro Run;induction Run as[index m Done|index before after Active Rest IH];intros targets processed Index State Bound.
 - pose proof(state_count _ _ _ _ _ _ _ _ State)as Count;pose proof(state_processed _ _ _ _ _ _ _ _ State)as Prefix.
   assert(Equal:processed=List.length targets)by lia;subst processed;exact State.
 - pose proof(state_count _ _ _ _ _ _ _ _ State)as Count.
   assert(Inside:(processed<List.length targets)%nat)by lia.
   assert(IndexWord:index=W(Z.of_nat processed)).
   { apply U_injective;rewrite U_W,<-Index;rewrite Z.mod_small by apply U_range;reflexivity. }
   apply IH with(processed:=Datatypes.S processed).
   + rewrite(position_word index processed Index);apply(encoded_unsigned(List.length targets)processed Inside).
     rewrite <-Count;exact(proj2(U_range total)).
   + rewrite IndexWord;exact(one before target heads tails next total targets processed State Inside Bound).
   + exact Bound.
Qed.
Theorem frame target total heads tails next index before after:
 BucketRun target total heads tails next index before after->AguaLHoistFrame.HoistFrame before after.
Proof.
 intro Run;induction Run;[apply AguaLHoistFrame.refl|].
 eapply AguaLHoistFrame.trans;[apply AguaLHoistBucketMemory.frame|exact IHRun].
Qed.
End AguaLHoistBucketSource.
Print Assumptions AguaLHoistBucketSource.trace.
