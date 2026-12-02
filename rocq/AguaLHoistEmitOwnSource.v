(** The optional own-row action emits one original row exactly when the
    source target is None; encoded nonzero targets emit no own row. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory SourceHoistTargetBounds SourceHoistBuckets
 AguaLHoistTargetArray AguaLHoistSourceIndex AguaLHoistIndexWords AguaLHoistBucketState
 AguaLHoistEmitOwn AguaLHoistEmissionFrame AguaLHoistCopyRows AguaLPinVectorWrites AguaLPinVectorRead AguaLPinVectorCompose.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLHoistTargetArray AguaLHoistSourceIndex AguaLHoistIndexWords
 AguaLHoistBucketState AguaLHoistEmissionFrame AguaLPinVectorWrites AguaLPinVectorRead AguaLPinVectorCompose.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistEmitOwnSource.
Definition ownEntries(slot:option nat)(position:nat):list nat:=match slot with None=>[position]|Some _=>[]end.
Local Opaque U W add readWord set64.
Theorem writes m order target out targets size position offset slot:
 TargetArray m target targets->SourceHoistTargetBounds.TargetBelow size targets->
 nth_error targets position=Some slot->Capacity m out size->
 (offset+List.length(ownEntries slot position)<=size)%nat->
 U(AguaLHoistEmitOwn.ownCursor m target(W(Z.of_nat offset))(W(Z.of_nat position)))=
  Z.of_nat(offset+List.length(ownEntries slot position))/\
 Writes out offset(AguaLHoistCopyRows.rows m order(ownEntries slot position))m
  (AguaLHoistEmitOwn.ownMemory m order target out(W(Z.of_nat offset))(W(Z.of_nat position))).
Proof.
 intros Targets Bound Found Geometry Room.
 pose proof(target_read m target targets position slot Targets Found)as Read.
 assert(Size:Z.of_nat size<wordModulus)by(destruct Geometry as[Small Available];pose proof(U_range out);lia).
 assert(Cursor:U(W(Z.of_nat offset))=Z.of_nat offset).
 { rewrite U_W;apply Z.mod_small;lia. }
 destruct slot as[selected|].
 - assert(Selected:(selected<size)%nat).
   { pose proof(SourceHoistBuckets.bounded_read size targets Bound position)as Limit.
     rewrite(nth_error_nth targets position None Found)in Limit;exact Limit. }
   unfold AguaLHoistEmitOwn.ownCursor,AguaLHoistEmitOwn.ownMemory;rewrite Read.
   cbn[pointer];rewrite(encoded_nonzero size selected Selected Size).
   cbn[ownEntries AguaLHoistCopyRows.rows List.length map];rewrite Nat.add_0_r;split;[exact Cursor|constructor].
 - unfold AguaLHoistEmitOwn.ownCursor,AguaLHoistEmitOwn.ownMemory;rewrite Read.
   cbn[pointer];rewrite X64Words.eqb_refl.
   assert(Active:U(W(Z.of_nat offset))<Z.of_nat size)by(rewrite Cursor;cbn[ownEntries List.length]in Room;lia).
   split.
   + rewrite(next_cursor size(W(Z.of_nat offset))Active Size),Cursor;cbn[ownEntries List.length];rewrite Nat2Z.inj_add;reflexivity.
   + cbn[ownEntries AguaLHoistCopyRows.rows map].
     rewrite <-(address_add out offset);apply put;[|constructor].
     unfold bound;apply Z.ltb_lt;rewrite address_unsigned;destruct Geometry as[Small Available];cbn[ownEntries List.length]in Room;lia.
Qed.
End AguaLHoistEmitOwnSource.
Print Assumptions AguaLHoistEmitOwnSource.writes.
