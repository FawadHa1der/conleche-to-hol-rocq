(** One actual emission iteration writes exactly its source bucket followed
    by its optional own row, with the source-derived next cursor. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory SourceHoistTargetBounds SourceHoistBuckets
 SourceHoistEmissionCursor AguaLHoistBucketState AguaLHoistChainLoop AguaLHoistEmitOwn
 AguaLHoistEmissionFrame AguaLHoistCopyRows AguaLHoistChainWrites AguaLHoistEmitOwnSource
 AguaLHoistBucketOutputFrame AguaLHoistRowsFrame AguaLPinVectorWrites AguaLPinVectorCompose.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLHoistBucketState AguaLHoistChainLoop
 AguaLHoistEmissionFrame AguaLPinVectorWrites.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistEmitRowSource.
Definition bucketEnd targets size position:=
 (SourceHoistEmissionCursor.cursor targets size position+List.length(SourceHoistBuckets.bucket targets size position))%nat.
Local Opaque U W add readWord set64.
Theorem row order total target heads tails next out targets position before chainCursor middle:
 BucketState before target heads tails next total targets(List.length targets)->
 SourceHoistTargetBounds.TargetBelow(List.length targets)targets->(position<List.length targets)%nat->
 Capacity before out(List.length targets)->U order+U total<=U out->U next+U total<=U out->
 ChainRun order next out(W(Z.of_nat(SourceHoistEmissionCursor.cursor targets(List.length targets)position)))
  (readWord before(tier0 200)(add heads(W(Z.of_nat position))))before chainCursor middle->
 U(AguaLHoistEmitOwn.ownCursor middle target chainCursor(W(Z.of_nat position)))=
  Z.of_nat(SourceHoistEmissionCursor.cursor targets(List.length targets)(Datatypes.S position))/\
 Writes out(SourceHoistEmissionCursor.cursor targets(List.length targets)position)
  (AguaLHoistCopyRows.rows before order(SourceHoistBuckets.row targets(List.length targets)position))before
  (AguaLHoistEmitOwn.ownMemory middle order target out chainCursor(W(Z.of_nat position)))/\
 BucketState(AguaLHoistEmitOwn.ownMemory middle order target out chainCursor(W(Z.of_nat position)))
  target heads tails next total targets(List.length targets).
Proof.
 intros State Bound Inside Geometry OrderSeparate NextSeparate Run.
 destruct(AguaLHoistChainWrites.bucket order total target heads tails next out targets position before chainCursor middle
  State Bound Inside Geometry OrderSeparate NextSeparate Run)as[ChainCursor[ChainWritten MiddleState]].
 pose proof(state_count _ _ _ _ _ _ _ _ State)as Count.
 destruct(nth_error targets position)as[slot|]eqn:Found;[|apply nth_error_None in Found;lia].
 assert(Row:SourceHoistBuckets.row targets(List.length targets)position=
  SourceHoistBuckets.bucket targets(List.length targets)position++AguaLHoistEmitOwnSource.ownEntries slot position).
 { unfold SourceHoistBuckets.row;rewrite(nth_error_nth targets position None Found);destruct slot;reflexivity. }
 assert(NextCursor:SourceHoistEmissionCursor.cursor targets(List.length targets)(Datatypes.S position)=
  (bucketEnd targets(List.length targets)position+List.length(AguaLHoistEmitOwnSource.ownEntries slot position))%nat).
 { rewrite SourceHoistEmissionCursor.next_cursor,Row,app_length;unfold bucketEnd;lia. }
 assert(RowRoom:(bucketEnd targets(List.length targets)position+
  List.length(AguaLHoistEmitOwnSource.ownEntries slot position)<=List.length targets)%nat).
 { pose proof(SourceHoistEmissionCursor.row_room targets(List.length targets)position Bound Inside)as Room.
   rewrite Row,app_length in Room;unfold bucketEnd;lia. }
 assert(SmallChain:U out+Z.of_nat(SourceHoistEmissionCursor.cursor targets(List.length targets)position+
  List.length(AguaLHoistCopyRows.rows before order(SourceHoistBuckets.bucket targets(List.length targets)position)))<=wordModulus).
 { unfold AguaLHoistCopyRows.rows;rewrite map_length;unfold bucketEnd in RowRoom;destruct Geometry as[Small Available];lia. }
 assert(CursorWord:chainCursor=W(Z.of_nat(bucketEnd targets(List.length targets)position))).
 { apply U_injective;rewrite U_W;change(Z.of_nat(bucketEnd targets(List.length targets)position))with
   (Z.of_nat(SourceHoistEmissionCursor.cursor targets(List.length targets)position+List.length(SourceHoistBuckets.bucket targets(List.length targets)position))).
   rewrite <-ChainCursor,Z.mod_small by apply U_range;reflexivity. }
 assert(OwnBounds:Forall(fun node=>(node<List.length targets)%nat)(AguaLHoistEmitOwnSource.ownEntries slot position)).
 { destruct slot;cbn[AguaLHoistEmitOwnSource.ownEntries];constructor;[exact Inside|constructor]. }
 assert(OwnRows:AguaLHoistCopyRows.rows middle order(AguaLHoistEmitOwnSource.ownEntries slot position)=
  AguaLHoistCopyRows.rows before order(AguaLHoistEmitOwnSource.ownEntries slot position)).
 { eapply AguaLHoistRowsFrame.rows with(size:=List.length targets);[exact ChainWritten|exact SmallChain|rewrite <-Count;exact OrderSeparate|exact OwnBounds]. }
 destruct(AguaLHoistEmitOwnSource.writes middle order target out targets(List.length targets)position
  (bucketEnd targets(List.length targets)position)slot(state_target _ _ _ _ _ _ _ _ MiddleState)Bound Found
  (AguaLHoistRowsFrame.capacity out _ _ before middle(List.length targets)ChainWritten Geometry)RowRoom)
  as[OwnCursor OwnWritten].
 rewrite OwnRows in OwnWritten;rewrite <-CursorWord in OwnCursor,OwnWritten.
 assert(Written:Writes out(SourceHoistEmissionCursor.cursor targets(List.length targets)position)
  (AguaLHoistCopyRows.rows before order(SourceHoistBuckets.row targets(List.length targets)position))before
  (AguaLHoistEmitOwn.ownMemory middle order target out chainCursor(W(Z.of_nat position)))).
 { rewrite Row;unfold AguaLHoistCopyRows.rows;rewrite map_app.
   eapply AguaLPinVectorCompose.append;[exact ChainWritten|].
   rewrite map_length;exact OwnWritten. }
 split;[rewrite NextCursor;exact OwnCursor|split;[exact Written|]].
 eapply AguaLHoistBucketOutputFrame.writes;[exact State|exact NextSeparate|exact Written|].
 unfold AguaLHoistCopyRows.rows;rewrite map_length.
 pose proof(SourceHoistEmissionCursor.row_room targets(List.length targets)position Bound Inside)as Room.
 destruct Geometry as[Small Available];lia.
Qed.
End AguaLHoistEmitRowSource.
Print Assumptions AguaLHoistEmitRowSource.row.
