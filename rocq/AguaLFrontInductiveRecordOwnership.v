(** Physical ownership for non-rule inductive records. Each in-range field
    store preserves the allocation header, all neighboring records and the
    separate nested-list/rule workspace. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInductiveWorkCode
 AguaLFrontInductiveWorkBlock AguaLFrontInductiveWorkBlockWrite AguaLFrontInductiveFieldPutCode.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInductiveWorkCode
 AguaLFrontInductiveWorkBlock AguaLFrontInductiveWorkBlockWrite AguaLFrontInductiveFieldPutCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecordOwnership.
Definition RecordOwned m base size:=WorkReady m 70/\WorkBlock m 70 base size.
Record RecordPreserved m final base size:Prop:={
 record_preserved_owned:RecordOwned final base size;
 record_preserved_header:readWord final(tier0 70)(W 0)=readWord m(tier0 70)(W 0);
 record_preserved_frame:WordStoreFrame[70]%nat m final;
 record_preserved_outside:forall index,U index<U base\/U base+U size<=U index->
 readWord final(tier0 70)index=readWord m(tier0 70)index
}.
Local Opaque U W add.
Theorem record_owned_frame allowed m final base size:
 WordStoreFrame allowed m final->~In 70%nat allowed->RecordOwned m base size->RecordOwned final base size.
Proof.
 intros Frame Other Owned;unfold RecordOwned,WorkReady,WorkSmall,WorkBlock,readWord in *.
 rewrite(word_store_arrays _ _ _ Frame(tier0 70)Other);exact Owned.
Qed.
Theorem record_preserved_refl m base size:RecordOwned m base size->RecordPreserved m m base size.
Proof. intro Owned;constructor;[exact Owned|reflexivity|apply word_store_refl|intros;reflexivity]. Qed.
Theorem record_preserved_trans m middle final base size:
 RecordPreserved m middle base size->RecordPreserved middle final base size->RecordPreserved m final base size.
Proof.
 intros[FirstOwned FirstHeader FirstFrame FirstOutside][LastOwned LastHeader LastFrame LastOutside].
 constructor;[exact LastOwned|rewrite LastHeader;exact FirstHeader|eapply word_store_trans;[exact FirstFrame|exact LastFrame]|].
 intros index Outside;rewrite LastOutside,FirstOutside by exact Outside;reflexivity.
Qed.
Theorem record_field_preserved m kind base size offset value:
 U kind<>3->RecordOwned m base size->U offset<U size->
 RecordPreserved m(indFieldMemory m kind base offset value)base size/\
 readWord(indFieldMemory m kind base offset value)(tier0 70)(add base offset)=value/\
 (forall other,U other<U size->offset<>other->
 readWord(indFieldMemory m kind base offset value)(tier0 70)(add base other)=readWord m(tier0 70)(add base other)).
Proof.
 intros Kind[Ready Block]Offset;unfold indFieldMemory,indFieldArray.
 assert(NotRule:(U kind=?3)=false)by(apply Z.eqb_neq;exact Kind);rewrite NotRule.
 destruct(work_block_field_write m 70 base size offset value Ready Block Offset)
 as[FinalReady[FinalBlock[Header[Read Frame]]]].
 split;[constructor;[split;assumption|exact Header|exact Frame|intros index Outside;exact(work_block_field_outside m 70 base size offset value index Ready Block Offset Outside)]|].
 split;[exact Read|intros other Bound Different;exact(work_block_field_other m 70 base size offset value other Ready Block Offset Bound Different)].
Qed.
End AguaLFrontInductiveRecordOwnership.
Print Assumptions AguaLFrontInductiveRecordOwnership.record_field_preserved.
