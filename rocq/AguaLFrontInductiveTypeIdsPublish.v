(** Exact physical constructor-ID publication retains all earlier record
    fields and nested allocations, with the real pointer/count readbacks. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment AguaLFrontInductiveIdVector
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRecordPair AguaLFrontInductiveRecordPairOther
 AguaLFrontInductiveFieldPutCode AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveNListIdsReadback
 AguaLFrontInductiveRuleVectorFrame AguaLFrontInductiveFieldStoreFrame AguaLFrontInductiveRecEnvironment.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment AguaLFrontInductiveIdVector
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRecordPair AguaLFrontInductiveRecordPairOther
 AguaLFrontInductiveFieldPutCode AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveNListIdsReadback
 AguaLFrontInductiveRuleVectorFrame AguaLFrontInductiveFieldStoreFrame AguaLFrontInductiveRecEnvironment.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeIdsPublish.
Local Opaque U W add.
Theorem type_ids_publish m populated base vector count ids:
 RecordOwned m base(W 11)->WorkReady populated 71->
 WorkSegment populated 71 vector(map(fun n=>W(Z.of_nat n))ids)->
 WordStoreFrame[71]%nat m populated->WorkPrefix m populated 71(readWord m(tier0 71)(W 0))->
 U vector=U(readWord m(tier0 71)(W 0))+1->U count=Z.of_nat(List.length ids)->
 Forall(fun n=>Z.of_nat n<wordModulus)ids->
 bound(add base(W 3))(words populated(tier0 70))=true->
 bound(add base(W 4))(words(indFieldMemory populated(W 0)base(W 3)vector)(tier0 70))=true->
 let final:=indNListIdsMemory populated(W 0)base(W 3)vector count in
 RecPreserved m final base/\IdVector final vector ids/\
 readWord final(tier0 70)(add base(W 3))=vector/\
 readWord final(tier0 70)(add base(W 4))=W(Z.of_nat(List.length ids))/\
 (forall other,U other<11->W 3<>other->W 4<>other->
 readWord final(tier0 70)(add base other)=readWord m(tier0 70)(add base other)).
Proof.
 intros Owned Ready Segment Frame Prefix Fresh Count Ranges PointerBound CountBound;cbn zeta.
 assert(OtherRecord:~In 70%nat[71%nat])by(cbn;intuition discriminate).
 assert(OtherList:~In 71%nat[70%nat])by(cbn;intuition discriminate).
 assert(PopulatedOwned:RecordOwned populated base(W 11)).
 { eapply record_owned_frame;[exact Frame|exact OtherRecord|exact Owned]. }
 pose proof(record_pair_preserved populated(W 0)base(W 11)(W 3)vector count
 ltac:(change(0<>3);lia)PopulatedOwned ltac:(change(3+2<=11);lia))as Published.
 pose proof(record_preserved_frame _ _ _ _ Published)as Fields.
 pose proof(id_vector_segment populated vector ids Ready Segment Ranges)as Vector.
 pose proof(proj1(proj2 Segment))as Header;rewrite map_length in Header.
 destruct(ind_nlist_ids_fields_readback populated(W 0)base(W 3)vector count PointerBound CountBound)as[Pointer CountRead].
 change(indFieldArray(W 0))with(tier0 70)in Pointer,CountRead.
 change(add(W 3)(W 1))with(W 4)in CountRead.
 assert(CountWord:count=W(Z.of_nat(List.length ids)))by(rewrite <-Count;symmetry;apply W_U).
 split.
 - constructor;[exact(record_preserved_owned _ _ _ _ Published)| | | | | |].
   + rewrite(record_preserved_header _ _ _ _ Published);exact(work_read_frame _ _ _ 70(W 0)Frame OtherRecord).
   + intros index Outside;rewrite(record_preserved_outside _ _ _ _ Published index Outside);exact(work_read_frame _ _ _ 70 index Frame OtherRecord).
   + eapply work_ready_frame;[exact Fields|exact OtherList|exact Ready].
   + rewrite(work_read_frame _ _ _ 71(W 0)Fields OtherList);lia.
   + intros index Bound;rewrite(work_read_frame _ _ _ 71 index Fields OtherList);apply Prefix;exact Bound.
   + eapply word_store_trans.
     * eapply word_store_widen;[|exact Frame];cbn;intuition.
     * eapply word_store_widen;[|exact Fields];cbn;intuition.
 - split;[eapply id_vector_frame;[exact Fields|exact OtherList|exact Vector]|split;[exact Pointer|split;[rewrite <-CountWord;exact CountRead|]]].
   intros other Bound First Second.
   rewrite(record_pair_other populated(W 0)base(W 11)(W 3)vector count other ltac:(change(0<>3);lia)PopulatedOwned ltac:(change(3+2<=11);lia)Bound First Second).
   exact(work_read_frame _ _ _ 70(add base other)Frame OtherRecord).
Qed.
End AguaLFrontInductiveTypeIdsPublish.
Print Assumptions AguaLFrontInductiveTypeIdsPublish.type_ids_publish.
