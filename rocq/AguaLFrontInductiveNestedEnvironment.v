(** Nested object/list fields grow real scratch arenas while retaining all
    old allocations outside the enclosing record currently being filled. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveRecordPair AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveRuleVectorFrame
 AguaLFrontInductiveFieldStoreFrame AguaLFrontInductiveRecListEnvironment.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveRecordPair AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveRuleVectorFrame
 AguaLFrontInductiveFieldStoreFrame AguaLFrontInductiveRecListEnvironment.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveNestedEnvironment.
Record NestedPreserved m final parent size:Prop:={
 nested_owned:RecordOwned final parent size;
 nested_record_growth:U(readWord m(tier0 70)(W 0))<=U(readWord final(tier0 70)(W 0));
 nested_lists:WorkReady final 71;
 nested_list_growth:U(readWord m(tier0 71)(W 0))<=U(readWord final(tier0 71)(W 0));
 nested_record_prefix:forall index,0<U index<=U(readWord m(tier0 70)(W 0))->
 U index<U parent\/U parent+U size<=U index->readWord final(tier0 70)index=readWord m(tier0 70)index;
 nested_list_prefix:WorkPrefix m final 71(readWord m(tier0 71)(W 0));
 nested_frame:WordStoreFrame[70;71]%nat m final
}.
Local Opaque U W add.
Theorem record_owned_grown m final parent size:
 RecordOwned m parent size->RecListPreserved m final->RecordOwned final parent size.
Proof.
 intros[Ready Block]Preserved;split;[exact(rec_list_records _ _ Preserved)|].
 exact(work_block_header_growth m final 70 parent size Block(rec_list_record_growth _ _ Preserved)).
Qed.
Theorem nested_pair_publish m middle kind parent size offset vector count:
 RecordOwned m parent size->RecListPreserved m middle->U kind<>3->U offset+2<=U size->
 RecordPreserved middle(indNListIdsMemory middle kind parent offset vector count)parent size/\
 NestedPreserved m(indNListIdsMemory middle kind parent offset vector count)parent size.
Proof.
 intros Owned Preserved Kind Fits.
 pose proof(record_pair_preserved middle kind parent size offset vector count Kind(record_owned_grown m middle parent size Owned Preserved)Fits)as Published.
 split;[exact Published|].
 destruct Preserved as[Ready Lists Growth ListGrowth Prefix ListPrefix Frame].
 destruct Published as[FinalOwned Header PublishedFrame Outside].
 assert(Other:~In 71%nat[70%nat])by(cbn;intuition discriminate).
 constructor;[exact FinalOwned|rewrite Header;exact Growth| | | | |].
 - eapply work_ready_frame;[exact PublishedFrame|exact Other|exact Lists].
 - rewrite(work_read_frame _ _ _ 71(W 0)PublishedFrame Other);exact ListGrowth.
 - intros index Bound Out;rewrite Outside by exact Out;apply Prefix;exact Bound.
 - intros index Bound;rewrite(work_read_frame _ _ _ 71 index PublishedFrame Other);apply ListPrefix;exact Bound.
 - eapply word_store_trans;[exact Frame|];eapply word_store_widen;[|exact PublishedFrame];cbn;intuition.
Qed.
Theorem nested_preserved_trans m middle final parent size:
 NestedPreserved m middle parent size->NestedPreserved middle final parent size->NestedPreserved m final parent size.
Proof.
 intros[AO ARG AL ALG ARP ALP AF][BO BRG BL BLG BRP BLP BF].
 constructor;try assumption;try lia.
 - intros index Bound Out;rewrite BRP;[apply ARP;assumption|lia|exact Out].
 - intros index Bound;rewrite BLP;[apply ALP;exact Bound|lia].
 - eapply word_store_trans;[exact AF|exact BF].
Qed.
End AguaLFrontInductiveNestedEnvironment.
Print Assumptions AguaLFrontInductiveNestedEnvironment.nested_pair_publish.
