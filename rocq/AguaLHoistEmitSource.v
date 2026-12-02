(** The complete actual emission trace writes exactly the source stable
    permutation of the original row handles, without assuming an output list. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory SourceHoistTargetBounds SourceHoistBuckets
 SourceHoistBucketSort SourceHoistSort SourceHoistEmissionCursor AguaLHoistBucketState AguaLHoistEmitOwn AguaLHoistEmitLoop
 AguaLHoistEmissionFrame AguaLHoistCopyRows AguaLHoistEmitRowSource AguaLHoistRowsFrame
 AguaLPinVectorWrites AguaLPinVectorCompose.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLHoistBucketState AguaLHoistEmitLoop
 AguaLHoistEmissionFrame AguaLPinVectorWrites.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistEmitSource.
Local Opaque U W add readWord set64.
Theorem suffix order total target heads next out cursor index before after:
 EmitRun order total target heads next out cursor index before after->forall tails targets position,
 BucketState before target heads tails next total targets(List.length targets)->
 SourceHoistTargetBounds.TargetBelow(List.length targets)targets->(position<=List.length targets)%nat->
 U index=Z.of_nat position->cursor=W(Z.of_nat(SourceHoistEmissionCursor.cursor targets(List.length targets)position))->
 Capacity before out(List.length targets)->U order+U total<=U out->U next+U total<=U out->
 Writes out(SourceHoistEmissionCursor.cursor targets(List.length targets)position)
  (AguaLHoistCopyRows.rows before order(SourceHoistEmissionCursor.suffix targets(List.length targets)position))before after.
Proof.
 intro Run;induction Run as[cursor index m Done|cursor index before chainCursor middle after Active Chain Rest IH];
  intros tails targets position State Bound Position Index Cursor Geometry OrderSeparate NextSeparate.
 - pose proof(state_count _ _ _ _ _ _ _ _ State)as Count.
   assert(End:position=List.length targets)by lia;subst position;rewrite SourceHoistEmissionCursor.suffix_done;constructor.
 - pose proof(state_count _ _ _ _ _ _ _ _ State)as Count.
   assert(Inside:(position<List.length targets)%nat)by lia.
   assert(Size:Z.of_nat(List.length targets)<wordModulus)by(rewrite <-Count;exact(proj2(U_range total))).
   assert(IndexWord:index=W(Z.of_nat position)).
   { apply U_injective;rewrite U_W,<-Index,Z.mod_small by apply U_range;reflexivity. }
   rewrite IndexWord,Cursor in Chain.
   destruct(AguaLHoistEmitRowSource.row order total target heads tails next out targets position before chainCursor middle
    State Bound Inside Geometry OrderSeparate NextSeparate Chain)as[NewCursor[Written NewState]].
   assert(NextIndex:U(add(W(Z.of_nat position))(W 1))=Z.of_nat(Datatypes.S position)).
   { rewrite <-IndexWord,(next_cursor(List.length targets)index ltac:(lia)Size),Index,Nat2Z.inj_succ;reflexivity. }
   assert(CursorWord:AguaLHoistEmitOwn.ownCursor middle target chainCursor(W(Z.of_nat position))=
    W(Z.of_nat(SourceHoistEmissionCursor.cursor targets(List.length targets)(Datatypes.S position)))).
   { apply U_injective;rewrite U_W,<-NewCursor,Z.mod_small by apply U_range;reflexivity. }
   assert(Small:U out+Z.of_nat(SourceHoistEmissionCursor.cursor targets(List.length targets)position+
    List.length(AguaLHoistCopyRows.rows before order(SourceHoistBuckets.row targets(List.length targets)position)))<=wordModulus).
   { unfold AguaLHoistCopyRows.rows;rewrite map_length.
     pose proof(SourceHoistEmissionCursor.row_room targets(List.length targets)position Bound Inside)as Room.
     destruct Geometry as[Limit Available];lia. }
   rewrite IndexWord in IH.
   pose proof(IH tails targets(Datatypes.S position)NewState Bound ltac:(lia)NextIndex CursorWord
    (AguaLHoistRowsFrame.capacity out _ _ before _ (List.length targets)Written Geometry)OrderSeparate NextSeparate)as Following.
   assert(Rows:AguaLHoistCopyRows.rows(AguaLHoistEmitOwn.ownMemory middle order target out chainCursor(W(Z.of_nat position)))order
     (SourceHoistEmissionCursor.suffix targets(List.length targets)(Datatypes.S position))=
    AguaLHoistCopyRows.rows before order(SourceHoistEmissionCursor.suffix targets(List.length targets)(Datatypes.S position))).
   { eapply AguaLHoistRowsFrame.rows with(size:=List.length targets);[exact Written|exact Small|rewrite <-Count;exact OrderSeparate|apply SourceHoistEmissionCursor.suffix_bounded]. }
   rewrite Rows in Following;rewrite(SourceHoistEmissionCursor.suffix_next targets(List.length targets)position Inside).
   unfold AguaLHoistCopyRows.rows;rewrite map_app;eapply AguaLPinVectorCompose.append;[exact Written|].
   rewrite map_length,<-SourceHoistEmissionCursor.next_cursor;exact Following.
Qed.
Theorem complete order total target heads tails next out targets before after:
 BucketState before target heads tails next total targets(List.length targets)->
 SourceHoistTargetBounds.TargetBelow(List.length targets)targets->
 Capacity before out(List.length targets)->U order+U total<=U out->U next+U total<=U out->
 EmitRun order total target heads next out(W 0)(W 0)before after->
 Writes out 0(AguaLHoistCopyRows.rows before order(SourceHoistBuckets.emit targets(List.length targets)))before after.
Proof.
 intros State Bound Geometry OrderSeparate NextSeparate Run.
 pose proof(suffix order total target heads next out(W 0)(W 0)before after Run tails targets 0 State Bound
  ltac:(lia)ltac:(rewrite U_W;reflexivity)eq_refl Geometry OrderSeparate NextSeparate)as Written.
 unfold SourceHoistEmissionCursor.cursor,SourceHoistEmissionCursor.prefix,SourceHoistEmissionCursor.suffix in Written.
 rewrite Nat.sub_0_r in Written;cbn[seq flat_map List.length]in Written;exact Written.
Qed.
Theorem source_order order total target heads tails next out targets before after:
 BucketState before target heads tails next total targets(List.length targets)->
 SourceHoistTargetBounds.TargetBelow(List.length targets)targets->
 Capacity before out(List.length targets)->U order+U total<=U out->U next+U total<=U out->
 EmitRun order total target heads next out(W 0)(W 0)before after->
 Writes out 0(AguaLHoistCopyRows.rows before order(SourceHoistSort.order targets(List.length targets)))before after.
Proof.
 intros State Bound Geometry OrderSeparate NextSeparate Run.
 rewrite(SourceHoistBucketSort.exact_source_order targets(List.length targets)Bound).
 exact(complete order total target heads tails next out targets before after State Bound Geometry OrderSeparate NextSeparate Run).
Qed.
End AguaLHoistEmitSource.
Print Assumptions AguaLHoistEmitSource.source_order.
