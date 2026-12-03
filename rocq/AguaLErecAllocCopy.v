(** Source-only draft. Compose the actual allocator and recursive copy used
    by erec_ci. No allocation-address or recursive-callee contract is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLErecAlloc.
From ConLeche Require Import AguaLErecAllocMeaning.
From ConLeche Require Import AguaLDlpCopy.
From ConLeche Require Import AguaLDlpCopyWords.
From ConLeche Require Import AguaLErecWritePrefix.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLErecAlloc AguaLErecAllocMeaning
 AguaLDlpCopy AguaLDlpCopyWords AguaLErecWritePrefix.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLErecAllocCopy.
Local Opaque U W add readWord set64.
Lemma allocated_source_words count m base size source:
 sourceWords(allocated m base size)source count=sourceWords m source count.
Proof.
 revert source;induction count as[|count IH];intro source;[reflexivity|].
 cbn[sourceWords];rewrite IH;unfold allocated;rewrite read_word_set64_other by discriminate;reflexivity.
Qed.
Theorem execution p allocFuel copyFuel allocName copyName s size source allocation mid values final:
 lookup p allocName=Some allocFunction->lookup p copyName=Some(copyFunction copyName)->
 PoolSmall(heap s)->
 invoke p(exec p allocFuel)allocName[size]s=Ok(allocation,mid)->
 invoke p(exec p copyFuel)copyName[hd(W 0)allocation;source;size]mid=Ok(values,final)->
 exists base,
 allocation=[base]/\values=[W 0]/\locals mid=locals s/\locals final=locals s/\
 base=readWord(heap s)(tier0 1)(W 129)/\
 U base+U size<=Z.of_nat(List.length(words(heap s)(tier0 136)))/\
 U(readWord(heap final)(tier0 1)(W 129))=U base+U size/\
 heap final=writeWords(allocated(heap s)base size)base
  (sourceWords(heap s)source(Z.to_nat(U size)))/\
 (forall query,U query<U base->readWord(heap final)(tier0 136)query=readWord(heap s)(tier0 136)query).
Proof.
 intros AllocLookup CopyLookup Small Alloc Copy.
 destruct(AguaLErecAllocMeaning.meaning p allocFuel allocName s size allocation mid AllocLookup Small Alloc)
 as[MidLocals[base[Allocation Meaning]]].
 destruct Meaning as(Base & MidHeap & Room & Top & Pool & Frame & Bytes & Globals).
 rewrite Allocation in Copy;cbn[hd]in Copy.
 destruct(execution_words p copyFuel copyName mid base source size values final CopyLookup Copy)
 as[Values[FinalLocals FinalHeap]].
 assert(NoWrap:U base+U size<wordModulus)by(unfold PoolSmall in Small;lia).
 assert(FinalTop:U(readWord(heap final)(tier0 1)(W 129))=U base+U size).
 { rewrite(executed_copy_frame p copyFuel copyName mid base source size values final(tier0 1)(W 129)
    CopyLookup Copy ltac:(discriminate));exact Top. }
 assert(Written:heap final=writeWords(allocated(heap s)base size)base
  (sourceWords(heap s)source(Z.to_nat(U size)))).
 { rewrite FinalHeap,MidHeap,allocated_source_words;reflexivity. }
 exists base;split;[exact Allocation|split;[exact Values|split;[exact MidLocals|]]].
 split;[rewrite FinalLocals;exact MidLocals|split;[exact Base|split;[exact Room|]]].
 split;[exact FinalTop|split;[exact Written|]].
 intros query Earlier.
 rewrite(executed_copy_prefix p copyFuel copyName mid base source size values final query CopyLookup Copy NoWrap Earlier).
 apply Frame;left;discriminate.
Qed.
End AguaLErecAllocCopy.
Print Assumptions AguaLErecAllocCopy.execution.
