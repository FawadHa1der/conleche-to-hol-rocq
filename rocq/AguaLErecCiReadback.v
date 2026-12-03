(** Source-only follow-up outside accepted5541. Actual CI invocation produces
    the ordered record vector, including its low32 parameter copy, with room
    derived from the actual allocation and checked initialized capacity. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLBceState.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLAbiLayout.
From ConLeche Require Import AguaLAbiInitialHeap.
From ConLeche Require Import AguaLErecAlloc.
From ConLeche Require Import AguaLErecAllocMeaning.
From ConLeche Require Import AguaLErecInitializedPool.
From ConLeche Require Import AguaLDlpCopy.
From ConLeche Require Import AguaLDlpCopyWords.
From ConLeche Require Import AguaLErecWritePrefix.
From ConLeche Require Import AguaLErecCiCode.
From ConLeche Require Import AguaLErecCiWrites.
From ConLeche Require Import AguaLErecCiPool.
From ConLeche Require Import AguaLErecStoredFields.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory
 AguaLAbiLayout AguaLAbiInitialHeap AguaLErecAlloc AguaLErecAllocMeaning
 AguaLErecInitializedPool AguaLDlpCopy AguaLDlpCopyWords AguaLErecWritePrefix
 AguaLErecCiCode AguaLErecCiWrites AguaLErecStoredFields.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLErecCiReadback.
Local Opaque U W add readWord set64.
Lemma write_size values m base array:
 List.length(words(writeWords m base values)array)=List.length(words m array).
Proof.
 revert m base;induction values as[|value rest IH];intros m base;[reflexivity|].
 cbn[writeWords];rewrite IH,size_set64;reflexivity.
Qed.
Lemma allocated_fields m base size index kind slice amount:
 constantFields(allocated m base size)index kind slice amount=
 constantFields m index kind slice amount.
Proof.
 unfold constantFields,declWord,allocated;
 repeat rewrite read_word_set64_other by discriminate;reflexivity.
Qed.
Lemma copied_fields m base values index kind slice amount:
 constantFields(writeWords m base values)index kind slice amount=
 constantFields m index kind slice amount.
Proof.
 unfold constantFields,declWord;
 repeat rewrite other_array by discriminate;reflexivity.
Qed.
Theorem pool p fuel name allocName copyName index kind s values final:
 PoolSmall(heap s)->
 lookup p name=Some(ciFunction allocName copyName)->
 lookup p allocName=Some allocFunction->lookup p copyName=Some(copyFunction copyName)->
 invoke p(exec p fuel)name[index;kind]s=Ok(values,final)->
 exists lo amount base pointer,
 lo=readWord(heap s)(tier0 67)(add(W 3)(mul(W 8)index))/\
 amount=readWord(heap s)(tier0 67)(add(W 4)(mul(W 8)index))/\
 base=readWord(heap s)(tier0 1)(W 129)/\values=[pointer]/\
 U pointer=U base+U amount/\U pointer+8<wordModulus/\
 recordWords(heap final)pointer 8=constantFields(heap s)index kind base amount/\
 U(readWord(heap final)(tier0 1)(W 129))=U pointer+8/\
 (forall query,U query<U base->readWord(heap final)(tier0 136)query=readWord(heap s)(tier0 136)query).
Proof.
 intros Small Lookup AllocLookup CopyLookup Run.
 destruct(AguaLErecCiPool.meaning p fuel name allocName copyName index kind s values final
  Small Lookup AllocLookup CopyLookup Run)
  as(lo & amount & base & pointer & copied & Lo & Amount & Base & Values & Copied & Heap & Pointer & Room & Top & Earlier).
 assert(NoWrap:U pointer+8<wordModulus)by(unfold PoolSmall in Small;lia).
 assert(RecordRoom:U pointer+8<=Z.of_nat(List.length(words(allocated copied pointer(W 8))(tier0 136)))).
 { rewrite Copied;unfold allocated;rewrite size_set64,write_size,size_set64;exact Room. }
 exists lo,amount,base,pointer.
 split;[exact Lo|split;[exact Amount|split;[exact Base|split;[exact Values|]]]].
 split;[exact Pointer|split;[exact NoWrap|split;[|split;assumption]]].
 rewrite Heap,(constant_record _ _ _ _ _ _ NoWrap RecordRoom),Copied.
 rewrite allocated_fields,copied_fields,allocated_fields;reflexivity.
Qed.
End AguaLErecCiReadback.
Print Assumptions AguaLErecCiReadback.pool.
