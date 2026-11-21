(** Publishing an enclosing record cannot overwrite a later owned constructor-object.
    This keeps full source slices and optional flag/value pairs while the parent is filled. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorTransport AguaLFrontInductiveRecOffsetWords.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorTransport AguaLFrontInductiveRecOffsetWords.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorRecordOutside.
Local Opaque U W add.
Theorem ctor_record_outside m final parent size base record:
 RecordPreserved m final parent size->RecordOwned m base(W 10)->CtorStored m base record->
 U parent+U size<=U base->RecordOwned final base(W 10)/\CtorStored final base record.
Proof.
 intros[Parent Header Frame Outside][Ready Block]Stored Separate.
 assert(Cells:forall offset,(offset<10)%nat->
 readWord final(tier0 70)(add base(W(Z.of_nat offset)))=readWord m(tier0 70)(add base(W(Z.of_nat offset)))).
 { intros offset Bound;apply Outside;right.
   assert(Index:U(W(Z.of_nat offset))<U(W 10)).
   { rewrite rec_offset_word by lia;change(U(W 10))with 10;lia. }
   rewrite(proj1(work_block_address m 70 base(W 10)(W(Z.of_nat offset))Ready Block Index)).
   pose proof(U_range(W(Z.of_nat offset)));lia. }
 split.
 - split;[exact(proj1 Parent)|eapply work_block_header_growth;[exact Block|rewrite Header;lia]].
 - intros index Bound;apply(ctor_field_transport m final base index record Bound Frame).
   + apply Cells;do 8(destruct index as[|index];[vm_compute;lia|]);lia.
   + intro Optional;destruct index as[|[|index]];try lia;
     [change(readWord final(tier0 70)(add base(W(Z.of_nat 7)))=readWord m(tier0 70)(add base(W(Z.of_nat 7))))|
      change(readWord final(tier0 70)(add base(W(Z.of_nat 9)))=readWord m(tier0 70)(add base(W(Z.of_nat 9))))];apply Cells;lia.
   + apply Stored;exact Bound.
Qed.
End AguaLFrontInductiveCtorRecordOutside.
Print Assumptions AguaLFrontInductiveCtorRecordOutside.ctor_record_outside.
