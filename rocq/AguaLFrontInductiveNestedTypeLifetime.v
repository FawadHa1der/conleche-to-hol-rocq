(** Previously published type objects survive later fields of the same enclosing
    block, including nested allocation and writes to the parent itself. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList
 AguaLFrontSourceConstantPayload AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveTypeStored AguaLFrontInductiveRecOffsetWords AguaLFrontInductiveIdVector AguaLFrontInductiveNestedEnvironment AguaLFrontInductiveTypeVector AguaLFrontInductiveTypeVectorOutside.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList
 AguaLFrontSourceConstantPayload AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveTypeStored AguaLFrontInductiveRecOffsetWords AguaLFrontInductiveIdVector AguaLFrontInductiveNestedEnvironment AguaLFrontInductiveTypeVector AguaLFrontInductiveTypeVectorOutside.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveNestedTypeLifetime.
Local Opaque U W add.
Theorem nested_type_stored_retained m final parent size base record:
 RecordOwned m base(W 11)->TypeStored m base record->NestedPreserved m final parent size->
 U parent+U size<=U base->RecordOwned final base(W 11)/\TypeStored final base record.
Proof.
 intros[Ready Block]Stored[Parent Growth Lists ListGrowth Prefix ListPrefix Frame]Separate.
 pose proof(proj1 Parent)as FinalReady.
 assert(Cells:forall offset,(offset<11)%nat->
 readWord final(tier0 70)(add base(W(Z.of_nat offset)))=readWord m(tier0 70)(add base(W(Z.of_nat offset)))).
 { intros offset Bound;apply Prefix.
   - assert(Index:U(W(Z.of_nat offset))<U(W 11)).
     { rewrite rec_offset_word by exact Bound;change(U(W 11))with 11;lia. }
     exact(proj1(proj2(work_block_address m 70 base(W 11)(W(Z.of_nat offset))Ready Block Index))).
   - right;assert(Index:U(W(Z.of_nat offset))<U(W 11)).
     { rewrite rec_offset_word by exact Bound;change(U(W 11))with 11;lia. }
     rewrite(proj1(work_block_address m 70 base(W 11)(W(Z.of_nat offset))Ready Block Index)).
     pose proof(U_range(W(Z.of_nat offset)));lia. }
 split.
 - split;[exact FinalReady|eapply work_block_header_growth;[exact Block|exact Growth]].
 - intros index Bound;pose proof(Stored index Bound)as Field.
   assert(Offset:(typeFieldOffset index<11)%nat).
   { do 11(destruct index as[|index];[vm_compute;lia|]);lia. }
   unfold TypeFieldStored in *;destruct(typeFieldValue record index);try exact I.
   + destruct Field as[Read Range];split;[rewrite Cells by exact Offset;exact Read|exact Range].
   + rewrite Cells by exact Offset;exact Field.
   + destruct Field as[pointer[Read[ending Parsed]]];exists pointer;split;[rewrite Cells by exact Offset;exact Read|].
     exists ending;unfold frontInput;rewrite(word_store_bytes _ _ _ Frame);exact Parsed.
   + destruct Field as[pointer[Read[Count Vector]]];exists pointer;split;[rewrite Cells by exact Offset;exact Read|split].
     * change(readWord final(tier0 70)(add base(W(Z.of_nat 4)))=W(Z.of_nat(List.length values))).
       rewrite Cells by lia;exact Count.
     * eapply id_vector_retained;[exact Vector|exact Lists|exact ListGrowth|exact ListPrefix].
Qed.
Theorem nested_type_vector_retained m final parent size base records:
 NestedPreserved m final parent size->TypeVector m base records->
 U parent+U size<=U base->U base-1+11*Z.of_nat(List.length records)<wordModulus->TypeVector final base records.
Proof.
 intros Preserved Vector Separate Span index record Found;destruct(Vector index record Found)as[Owned Stored].
 apply(nested_type_stored_retained m final parent size(typeAddress base index)record Owned Stored Preserved).
 rewrite(type_vector_address _ base records index record Span Found);lia.
Qed.
End AguaLFrontInductiveNestedTypeLifetime.
Print Assumptions AguaLFrontInductiveNestedTypeLifetime.nested_type_stored_retained.
