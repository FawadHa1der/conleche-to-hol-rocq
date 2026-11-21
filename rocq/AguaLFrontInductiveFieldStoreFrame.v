(** Physical inductive record fields preserve the separate list workspace.
    A wider finite footprint composes list construction and record publication. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment AguaLFrontInductiveFieldPutCode.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment AguaLFrontInductiveFieldPutCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveFieldStoreFrame.
Lemma word_store_widen allowed wider m final:
 (forall a,In a allowed->In a wider)->WordStoreFrame allowed m final->WordStoreFrame wider m final.
Proof.
 intros Contains[Arrays Sizes Bytes Globals];constructor;try assumption.
 intros a Outside;apply Arrays;intro Inside;apply Outside,Contains;exact Inside.
Qed.
Lemma work_segment_array m final array base values:
 words final(tier0 array)=words m(tier0 array)->WorkSegment m array base values->WorkSegment final array base values.
Proof. intros Same Segment;unfold WorkSegment,readWord in *;rewrite Same;exact Segment. Qed.
Lemma work_prefix_array m final array top:
 words final(tier0 array)=words m(tier0 array)->WorkPrefix m final array top.
Proof. intros Same i Inside;unfold readWord;rewrite Same;reflexivity. Qed.
Theorem ind_field_records_frame m kind base offset value:
 U kind<>3->WordStoreFrame[70]%nat m(indFieldMemory m kind base offset value).
Proof.
 intro Kind;unfold indFieldMemory,indFieldArray;destruct(U kind=?3)eqn:Rule.
 - apply Z.eqb_eq in Rule;contradiction.
 - apply word_store_write;left;reflexivity.
Qed.
End AguaLFrontInductiveFieldStoreFrame.
Print Assumptions AguaLFrontInductiveFieldStoreFrame.ind_field_records_frame.
