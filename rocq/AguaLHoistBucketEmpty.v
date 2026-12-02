(** The original first append establishes the source bucket's singleton
    head and tail while leaving every next link unchanged. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLHoistSourceIndex AguaLHoistIndexWords AguaLHoistTargetArray
 SourceHoistBuckets SourceHoistBucketPrefix AguaLHoistBucketMemory AguaLHoistBucketGeometry AguaLHoistBucketState
 AguaLHoistBucketWrite AguaLHoistBucketPointwise.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLHoistSourceIndex AguaLHoistIndexWords AguaLHoistTargetArray
 AguaLHoistBucketMemory AguaLHoistBucketState.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistBucketEmpty.
Local Opaque U W add readWord.
Theorem step m target heads tails next total targets processed position:
 BucketState m target heads tails next total targets processed->
 (processed<List.length targets)%nat->(position<List.length targets)%nat->
 nth_error targets processed=Some(Some position)->SourceHoistBuckets.bucket targets processed position=[]->
 BucketState(bucketMemory m target heads tails next(W(Z.of_nat processed)))
  target heads tails next total targets(Datatypes.S processed).
Proof.
 intros[Geometry Count Prefix Targets Heads Tails Links] Inside Position Found Empty.
 assert(Read:nth processed targets None=Some position)by exact(nth_error_nth targets processed None Found).
 assert(TargetRead:readWord m(tier0 200)(add target(W(Z.of_nat processed)))=indexWord position).
 { exact(target_read m target targets processed(Some position)Targets Found). }
 assert(Nonzero:eqb(indexWord position)(W 0)=false).
 { apply(encoded_nonzero(List.length targets)position Position);rewrite <-Count;exact(proj2(U_range total)). }
 assert(Head:readWord m(tier0 200)(add heads(W(Z.of_nat position)))=W 0).
 { pose proof(Heads position Position)as Value;unfold SourceHoistBucketPrefix.head in Value;rewrite Empty in Value;exact Value. }
 pose proof(AguaLHoistBucketWrite.geometry m target heads tails next total(W(Z.of_nat processed))Geometry)as AfterGeometry.
 unfold bucketMemory in AfterGeometry|-*;rewrite TargetRead,Nonzero in AfterGeometry|-*.
 assert(Readbacks:forall query,(query<List.length targets)%nat->
  let after:=appendMemory m heads tails next(W(Z.of_nat processed))(indexWord position)in
  readWord after(tier0 200)(add target(W(Z.of_nat query)))=readWord m(tier0 200)(add target(W(Z.of_nat query)))/\
  readWord after(tier0 200)(add heads(W(Z.of_nat query)))=
   (if Nat.eqb query position then indexWord processed else readWord m(tier0 200)(add heads(W(Z.of_nat query))))/\
  readWord after(tier0 200)(add tails(W(Z.of_nat query)))=
   (if Nat.eqb query position then indexWord processed else readWord m(tier0 200)(add tails(W(Z.of_nat query))))/\
  readWord after(tier0 200)(add next(W(Z.of_nat query)))=readWord m(tier0 200)(add next(W(Z.of_nat query)))).
 { intros query Query;apply(AguaLHoistBucketPointwise.empty_reads m target heads tails next total processed position Geometry);try assumption;lia. }
 constructor.
 - exact AfterGeometry.
 - exact Count.
 - lia.
 - intros query slot QueryRead;assert(Query:(query<List.length targets)%nat)by(apply nth_error_Some;rewrite QueryRead;discriminate).
   rewrite(proj1(Readbacks query Query));exact(Targets query slot QueryRead).
 - intros query Query;destruct(Readbacks query Query)as[TargetValue[HeadValue[TailValue LinkValue]]].
   rewrite HeadValue,(SourceHoistBucketPrefix.selected_heads targets processed position Read query),(Heads query Query).
   destruct(Nat.eqb query position)eqn:Same;[|reflexivity].
   apply Nat.eqb_eq in Same;subst query;unfold SourceHoistBucketPrefix.head;rewrite Empty;reflexivity.
 - intros query previous Query TailMeaning;rewrite(SourceHoistBucketPrefix.selected_tails targets processed position Read query)in TailMeaning.
   destruct(Readbacks query Query)as[TargetValue[HeadValue[TailValue LinkValue]]];rewrite TailValue.
   destruct(Nat.eqb query position)eqn:Same.
   + injection TailMeaning as Equal;subst previous;reflexivity.
   + exact(Tails query previous Query TailMeaning).
 - intros query Query;destruct(Readbacks query Query)as[TargetValue[HeadValue[TailValue LinkValue]]];rewrite LinkValue.
   rewrite(SourceHoistBucketPrefix.selected_links targets processed position Read query).
   unfold SourceHoistBucketPrefix.tail;rewrite Empty;exact(Links query Query).
Qed.
End AguaLHoistBucketEmpty.
Print Assumptions AguaLHoistBucketEmpty.step.
