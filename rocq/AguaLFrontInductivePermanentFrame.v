(** Permanent record writes preserve source-ID stores and separately allocated
    parameter vectors beyond the owned record. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontDeclMemoryFrame AguaLFrontParamPutRoom AguaLFrontParamPutValues AguaLFrontParamSlice
 AguaLFrontInductivePermanentOwnership.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontDeclMemoryFrame AguaLFrontParamPutRoom AguaLFrontParamPutValues AguaLFrontParamSlice
 AguaLFrontInductivePermanentOwnership.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductivePermanentFrame.
Theorem permanent_declaration_frame m final:
 WordStoreFrame[68]%nat m final->DeclWriteFrame m final.
Proof.
 intro Frame;constructor;[intros a Other;apply(word_store_arrays _ _ _ Frame);intro Member;apply Other;right;exact Member|apply(word_store_sizes _ _ _ Frame)].
Qed.
Local Opaque U W add.
Theorem permanent_parameter_words m final q size base count:
 PermanentPreserved m final q size->ParamReady m->ParamSlice m base count->
 U q+U size<=U base+1->paramWords final base count=paramWords m base count.
Proof.
 intros Preserved Ready Slice Before;unfold paramWords;apply map_ext_in;intros index Member;apply in_seq in Member.
 assert(Index:0<=Z.of_nat index<U count).
 { pose proof(U_range count);rewrite <-(Z2Nat.id(U count))by lia;lia. }
 apply(permanent_preserved_outside _ _ _ _ Preserved);right.
 rewrite(proj2(param_entry_unsigned m base count index(proj1 Ready)(param_slice_room m base count Ready Slice)ltac:(lia)));lia.
Qed.
End AguaLFrontInductivePermanentFrame.
Print Assumptions AguaLFrontInductivePermanentFrame.permanent_parameter_words.
