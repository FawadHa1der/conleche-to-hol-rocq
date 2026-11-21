(** Complete constructor metadata survives later allocations. Optional flags and present
    values are retained in their separate physical cells; absent values stay unconstrained. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList
 AguaLFrontSourceConstantPayload AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveCtorStored AguaLFrontInductiveRecOffsetWords.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList
 AguaLFrontSourceConstantPayload AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveCtorStored AguaLFrontInductiveRecOffsetWords.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorLifetime.
Local Opaque U W add.
Theorem ctor_stored_retained m final base record:
 RecordOwned m base(W 10)->CtorStored m base record->WorkReady final 70->
 U(readWord m(tier0 70)(W 0))<=U(readWord final(tier0 70)(W 0))->
 WorkPrefix m final 70(readWord m(tier0 70)(W 0))->WordStoreFrame[70;71]%nat m final->
 RecordOwned final base(W 10)/\CtorStored final base record.
Proof.
 intros[Ready Block]Stored FinalReady Growth Prefix Frame.
 assert(Cells:forall offset,(offset<10)%nat->
 readWord final(tier0 70)(add base(W(Z.of_nat offset)))=readWord m(tier0 70)(add base(W(Z.of_nat offset)))).
 { intros offset Bound;apply Prefix.
   assert(Index:U(W(Z.of_nat offset))<U(W 10)).
   { rewrite rec_offset_word by lia;change(U(W 10))with 10;lia. }
   exact(proj1(proj2(work_block_address m 70 base(W 10)(W(Z.of_nat offset))Ready Block Index))). }
 split.
 - split;[exact FinalReady|eapply work_block_header_growth;[exact Block|exact Growth]].
 - intros index Bound;pose proof(Stored index Bound)as Field.
   assert(Offset:(ctorFieldOffset index<10)%nat).
   { do 8(destruct index as[|index];[vm_compute;lia|]);lia. }
   assert(Optional:forall value,ctorFieldValue record index=CtorOptional value->(index<2)%nat).
   { intros value Value;do 8(destruct index as[|index];[try lia;try discriminate|]);lia. }
   assert(Next:(index<2)%nat->readWord final(tier0 70)(add base(add(W(Z.of_nat(ctorFieldOffset index)))(W 1)))=
   readWord m(tier0 70)(add base(add(W(Z.of_nat(ctorFieldOffset index)))(W 1)))).
   { intro Small;destruct index as[|[|index]];try lia;
     [change(readWord final(tier0 70)(add base(W(Z.of_nat 7)))=readWord m(tier0 70)(add base(W(Z.of_nat 7))))|
      change(readWord final(tier0 70)(add base(W(Z.of_nat 9)))=readWord m(tier0 70)(add base(W(Z.of_nat 9))))];apply Cells;lia. }
   unfold CtorFieldStored in *;destruct(ctorFieldValue record index)eqn:Value.
   + destruct value as[value|].
     * destruct Field as[Present[Read Range]];split;[rewrite Cells by exact Offset;exact Present|split].
       -- rewrite Next;[exact Read|eapply Optional;reflexivity].
       -- exact Range.
     * rewrite Cells by exact Offset;exact Field.
   + destruct Field as[Read Range];split;[rewrite Cells by exact Offset;exact Read|exact Range].
   + rewrite Cells by exact Offset;exact Field.
   + destruct Field as[pointer[Read[ending Parsed]]];exists pointer;split;[rewrite Cells by exact Offset;exact Read|].
     exists ending;unfold frontInput;rewrite(word_store_bytes _ _ _ Frame);exact Parsed.
Qed.
End AguaLFrontInductiveCtorLifetime.
Print Assumptions AguaLFrontInductiveCtorLifetime.ctor_stored_retained.
