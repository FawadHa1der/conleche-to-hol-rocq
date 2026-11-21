(** Ownership of a permanent DIND record. Field stores retain the allocation
    header and every neighboring record; no source validation is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontParamPutRoom AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock
 AguaLFrontInductiveWorkBlockWrite.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontParamPutRoom AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock
 AguaLFrontInductiveWorkBlockWrite.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductivePermanentOwnership.
Definition PermanentOwned m base size:=ParamReady m/\WorkBlock m 68 base size.
Record PermanentPreserved m final base size:Prop:={
 permanent_preserved_owned:PermanentOwned final base size;
 permanent_preserved_header:readWord final(tier0 68)(W 0)=readWord m(tier0 68)(W 0);
 permanent_preserved_frame:WordStoreFrame[68]%nat m final;
 permanent_preserved_outside:forall index,U index<U base\/U base+U size<=U index->
 readWord final(tier0 68)index=readWord m(tier0 68)index
}.
Local Opaque U W add.
Theorem permanent_preserved_refl m base size:PermanentOwned m base size->PermanentPreserved m m base size.
Proof. intro Owned;constructor;[exact Owned|reflexivity|apply word_store_refl|intros;reflexivity]. Qed.
Theorem permanent_preserved_trans m middle final base size:
 PermanentPreserved m middle base size->PermanentPreserved middle final base size->PermanentPreserved m final base size.
Proof.
 intros[FirstOwned FirstHeader FirstFrame FirstOutside][LastOwned LastHeader LastFrame LastOutside].
 constructor;[exact LastOwned|rewrite LastHeader;exact FirstHeader|eapply word_store_trans;[exact FirstFrame|exact LastFrame]|].
 intros index Outside;rewrite LastOutside,FirstOutside by exact Outside;reflexivity.
Qed.
Theorem permanent_field_preserved m base size offset value:
 PermanentOwned m base size->U offset<U size->
 PermanentPreserved m(set64 m(tier0 68)(add base offset)value)base size/\
 readWord(set64 m(tier0 68)(add base offset)value)(tier0 68)(add base offset)=value/\
 (forall other,U other<U size->offset<>other->
 readWord(set64 m(tier0 68)(add base offset)value)(tier0 68)(add base other)=readWord m(tier0 68)(add base other)).
Proof.
 intros[Ready Block]Offset.
 destruct(work_block_field_write m 68 base size offset value Ready Block Offset)
 as[FinalReady[FinalBlock[Header[Read Frame]]]].
 split;[constructor;[split;assumption|exact Header|exact Frame|intros index Outside;exact(work_block_field_outside m 68 base size offset value index Ready Block Offset Outside)]|].
 split;[exact Read|intros other Bound Different;exact(work_block_field_other m 68 base size offset value other Ready Block Offset Bound Different)].
Qed.
End AguaLFrontInductivePermanentOwnership.
Print Assumptions AguaLFrontInductivePermanentOwnership.permanent_field_preserved.
