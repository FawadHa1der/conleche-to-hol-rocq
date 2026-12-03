(** Source-only follow-up outside accepted5541. Read all six group fields
    from the actual callee's result; the allocation supplies the record room.
    The enclosing installation theorem separately derives the old-record
    bound, rather than assuming this callee-level premise at its entry. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLBceState.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLErecAlloc.
From ConLeche Require Import AguaLErecAllocMeaning.
From ConLeche Require Import AguaLErecVgCode.
From ConLeche Require Import AguaLErecVgReadback.
From ConLeche Require Import AguaLErecVgPool.
From ConLeche Require Import AguaLErecStoredFields.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory
 AguaLErecAlloc AguaLErecAllocMeaning AguaLErecVgCode AguaLErecVgReadback
 AguaLErecStoredFields.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLErecVgRecordReadback.
Local Opaque U W add readWord set64.
Lemma allocated_fields m base size pointer kind:
 groupFields(allocated m base size)pointer kind=groupFields m pointer kind.
Proof.
 unfold groupFields,allocated;
 repeat rewrite read_word_set64_other by discriminate;reflexivity.
Qed.
Theorem meaning p fuel name allocName pointer kind s values final:
 PoolSmall(heap s)->
 lookup p name=Some(vgFunction allocName)->lookup p allocName=Some allocFunction->
 U pointer+8<=U(readWord(heap s)(tier0 1)(W 129))->
 invoke p(exec p fuel)name[pointer;kind]s=Ok(values,final)->
 exists base,base=readWord(heap s)(tier0 1)(W 129)/\values=[base]/\
 U base+6<wordModulus/\
 recordWords(heap final)base 6=groupFields(heap s)pointer kind/\
 U(readWord(heap final)(tier0 1)(W 129))=U base+6/\
 PreservesBelow(heap s)(heap final)base.
Proof.
 intros Small Lookup AllocLookup Owned Run.
 destruct(AguaLErecVgPool.meaning p fuel name allocName pointer kind s values final
  Small Lookup AllocLookup Owned Run)as(base & Base & Values & Room & Heap & Top & Earlier).
 assert(NoWrap:U base+6<wordModulus)by(unfold PoolSmall in Small;lia).
 assert(RecordRoom:U base+6<=Z.of_nat(List.length(words(allocated(heap s)base(W 6))(tier0 136)))).
 { unfold allocated;rewrite size_set64;exact Room. }
 exists base;split;[exact Base|split;[exact Values|split;[exact NoWrap|split;[|split;assumption]]]].
 rewrite Heap,(group_record _ _ _ _ NoWrap RecordRoom),allocated_fields;reflexivity.
Qed.
End AguaLErecVgRecordReadback.
Print Assumptions AguaLErecVgRecordReadback.meaning.
