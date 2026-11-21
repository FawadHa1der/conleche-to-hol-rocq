(** Publishing an enclosing record cannot overwrite a later owned type-object.
    This keeps full source slices and nested rules while the parent is filled. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveTypeStored AguaLFrontInductiveTypeTransport AguaLFrontInductiveRecOffsetWords.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveTypeStored AguaLFrontInductiveTypeTransport AguaLFrontInductiveRecOffsetWords.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeRecordOutside.
Local Opaque U W add.
Theorem type_record_outside m final parent size base record:
 RecordPreserved m final parent size->RecordOwned m base(W 11)->TypeStored m base record->
 U parent+U size<=U base->RecordOwned final base(W 11)/\TypeStored final base record.
Proof.
 intros[Parent Header Frame Outside][Ready Block]Stored Separate.
 assert(Cells:forall offset,(offset<11)%nat->
 readWord final(tier0 70)(add base(W(Z.of_nat offset)))=readWord m(tier0 70)(add base(W(Z.of_nat offset)))).
 { intros offset Bound;apply Outside;right.
   assert(Index:U(W(Z.of_nat offset))<U(W 11)).
   { rewrite rec_offset_word by exact Bound;change(U(W 11))with 11;lia. }
   rewrite(proj1(work_block_address m 70 base(W 11)(W(Z.of_nat offset))Ready Block Index)).
   pose proof(U_range(W(Z.of_nat offset)));lia. }
 split.
 - split;[exact(proj1 Parent)|eapply work_block_header_growth;[exact Block|rewrite Header;lia]].
 - intros index Bound;apply(type_field_transport m final base index record Frame).
   + apply Cells;do 11(destruct index as[|index];[vm_compute;lia|]);lia.
   + change(readWord final(tier0 70)(add base(W(Z.of_nat 4)))=readWord m(tier0 70)(add base(W(Z.of_nat 4))));apply Cells;lia.
   + apply Stored;exact Bound.
Qed.
End AguaLFrontInductiveTypeRecordOutside.
Print Assumptions AguaLFrontInductiveTypeRecordOutside.type_record_outside.
