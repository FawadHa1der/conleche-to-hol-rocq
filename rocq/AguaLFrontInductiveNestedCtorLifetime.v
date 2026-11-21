(** Complete constructor metadata survives later allocations. Optional flags and present
    values are retained in their separate physical cells; absent values stay unconstrained. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList
 AguaLFrontSourceConstantPayload AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveCtorStored AguaLFrontInductiveRecOffsetWords AguaLFrontInductiveNestedEnvironment AguaLFrontInductiveCtorVector AguaLFrontInductiveCtorVectorOutside.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList
 AguaLFrontSourceConstantPayload AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveCtorStored AguaLFrontInductiveRecOffsetWords AguaLFrontInductiveNestedEnvironment AguaLFrontInductiveCtorVector AguaLFrontInductiveCtorVectorOutside.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveNestedCtorLifetime.
Local Opaque U W add.
Theorem nested_ctor_stored_retained m final parent size base record:
 RecordOwned m base(W 10)->CtorStored m base record->NestedPreserved m final parent size->
 U parent+U size<=U base->
 RecordOwned final base(W 10)/\CtorStored final base record.
Proof.
 intros[Ready Block]Stored[Parent Growth Lists ListGrowth Prefix ListPrefix Frame]Separate.
 pose proof(proj1 Parent)as FinalReady.
 assert(Cells:forall offset,(offset<10)%nat->
 readWord final(tier0 70)(add base(W(Z.of_nat offset)))=readWord m(tier0 70)(add base(W(Z.of_nat offset)))).
 { intros offset Bound.
   assert(Index:U(W(Z.of_nat offset))<U(W 10)).
   { rewrite rec_offset_word by lia;change(U(W 10))with 10;lia. }
   apply Prefix.
   - exact(proj1(proj2(work_block_address m 70 base(W 10)(W(Z.of_nat offset))Ready Block Index))).
   - right;rewrite(proj1(work_block_address m 70 base(W 10)(W(Z.of_nat offset))Ready Block Index)).
     pose proof(U_range(W(Z.of_nat offset)));lia. }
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
Theorem nested_ctor_vector_retained m final parent size base records:
 NestedPreserved m final parent size->CtorVector m base records->
 U parent+U size<=U base->U base-1+10*Z.of_nat(List.length records)<wordModulus->CtorVector final base records.
Proof.
 intros Preserved Vector Separate Span index record Found;destruct(Vector index record Found)as[Owned Stored].
 apply(nested_ctor_stored_retained m final parent size(ctorAddress base index)record Owned Stored Preserved).
 rewrite(ctor_vector_address _ base records index record Span Found);lia.
Qed.
End AguaLFrontInductiveNestedCtorLifetime.
Print Assumptions AguaLFrontInductiveNestedCtorLifetime.nested_ctor_stored_retained.
