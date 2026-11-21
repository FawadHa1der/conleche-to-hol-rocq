(** Typed type-object fields survive later record and constructor-ID allocations,
    using actual old-prefix lifetime in both physical scratch arenas. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList
 AguaLFrontSourceConstantPayload AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveTypeStored AguaLFrontInductiveRecOffsetWords AguaLFrontInductiveIdVector.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList
 AguaLFrontSourceConstantPayload AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveTypeStored AguaLFrontInductiveRecOffsetWords AguaLFrontInductiveIdVector.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeLifetime.
Local Opaque U W add.
Theorem type_stored_retained m final base record:
 RecordOwned m base(W 11)->TypeStored m base record->WorkReady final 70->WorkReady final 71->
 U(readWord m(tier0 70)(W 0))<=U(readWord final(tier0 70)(W 0))->
 U(readWord m(tier0 71)(W 0))<=U(readWord final(tier0 71)(W 0))->
 WorkPrefix m final 70(readWord m(tier0 70)(W 0))->WorkPrefix m final 71(readWord m(tier0 71)(W 0))->
 WordStoreFrame[70;71]%nat m final->RecordOwned final base(W 11)/\TypeStored final base record.
Proof.
 intros[Ready Block]Stored FinalReady Lists Growth ListGrowth Prefix ListPrefix Frame.
 assert(Cells:forall offset,(offset<11)%nat->
 readWord final(tier0 70)(add base(W(Z.of_nat offset)))=readWord m(tier0 70)(add base(W(Z.of_nat offset)))).
 { intros offset Bound;apply Prefix.
   assert(Index:U(W(Z.of_nat offset))<U(W 11)).
   { rewrite rec_offset_word by exact Bound;change(U(W 11))with 11;lia. }
   exact(proj1(proj2(work_block_address m 70 base(W 11)(W(Z.of_nat offset))Ready Block Index))). }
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
End AguaLFrontInductiveTypeLifetime.
Print Assumptions AguaLFrontInductiveTypeLifetime.type_stored_retained.
