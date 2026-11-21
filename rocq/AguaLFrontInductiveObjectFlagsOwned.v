(** Optional constructor flags fit the actual allocated object size and
    preserve its header, ownership and every word outside the object. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveWorkBlockWrite
 AguaLFrontInductiveFieldAllocCode AguaLFrontInductiveSizeCode AguaLFrontInductiveObjectListFlags.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveWorkBlockWrite
 AguaLFrontInductiveFieldAllocCode AguaLFrontInductiveSizeCode AguaLFrontInductiveObjectListFlags.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveObjectFlagsOwned.
Local Opaque U W add set64.
Theorem ind_object_flags_owned m kind base:
 WorkReady m(indFieldAllocArray kind)->WorkBlock m(indFieldAllocArray kind)base(indSizeValue kind)->
 let final:=indObjectFlagsMemory m kind base in
 WorkReady final(indFieldAllocArray kind)/\WorkBlock final(indFieldAllocArray kind)base(indSizeValue kind)/\
 readWord final(tier0(indFieldAllocArray kind))(W 0)=readWord m(tier0(indFieldAllocArray kind))(W 0)/\
 WordStoreFrame[indFieldAllocArray kind]m final/\
 (forall index,U index<U base\/U base+U(indSizeValue kind)<=U index->
 readWord final(tier0(indFieldAllocArray kind))index=readWord m(tier0(indFieldAllocArray kind))index)/\
 (eqb kind(W 1)=true->readWord final(tier0 70)(add base(W 6))=W 0/\readWord final(tier0 70)(add base(W 8))=W 0).
Proof.
 intros Ready Block final;unfold final,indObjectFlagsMemory;destruct(eqb kind(W 1))eqn:Constructor.
 - apply eqb_spec in Constructor;subst kind.
   change(indFieldAllocArray(W 1))with 70%nat in *;change(indSizeValue(W 1))with(W 10)in *.
   assert(Six:U(W 6)<U(W 10))by(change(6<10);lia).
   assert(Eight:U(W 8)<U(W 10))by(change(8<10);lia).
   destruct(work_block_field_write m 70 base(W 10)(W 6)(W 0)Ready Block Six)
   as[FirstReady[FirstBlock[FirstHeader[FirstRead FirstFrame]]]].
   destruct(work_block_field_write(set64 m(tier0 70)(add base(W 6))(W 0))70 base(W 10)(W 8)(W 0)FirstReady FirstBlock Eight)
   as[LastReady[LastBlock[LastHeader[LastRead LastFrame]]]].
   split;[exact LastReady|split;[exact LastBlock|split;[rewrite LastHeader;exact FirstHeader|split]]].
   + eapply word_store_trans;[exact FirstFrame|exact LastFrame].
   + split.
     * intros index Outside;rewrite(work_block_field_outside _ 70 base(W 10)(W 8)(W 0)index FirstReady FirstBlock Eight Outside).
       exact(work_block_field_outside m 70 base(W 10)(W 6)(W 0)index Ready Block Six Outside).
     * intros _;split;[|exact LastRead].
       rewrite(work_block_field_other _ 70 base(W 10)(W 8)(W 0)(W 6)FirstReady FirstBlock Eight Six);[exact FirstRead|].
       intro Equal;apply(f_equal U)in Equal;change(8=6)in Equal;discriminate.
 - split;[exact Ready|split;[exact Block|split;[reflexivity|split;[apply word_store_refl|split]]]].
   + intros;reflexivity.
   + discriminate.
Qed.
End AguaLFrontInductiveObjectFlagsOwned.
Print Assumptions AguaLFrontInductiveObjectFlagsOwned.ind_object_flags_owned.
