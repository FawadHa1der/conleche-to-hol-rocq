(** Successful erec_alloc derives an unwrapped fresh interval and the exact
    next top. The pool and every location outside CTL[129] remain unchanged. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLArenaWriteRecordValue.
From ConLeche Require Import AguaLFrontIdGet.
From ConLeche Require Import AguaLErecAlloc.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecordValue AguaLFrontIdGet AguaLErecAlloc.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLErecAllocMeaning.
Definition PoolSmall m:=Z.of_nat(List.length(words m(tier0 136)))<wordModulus.
Definition Outcome m size base after:=
 base=readWord m(tier0 1)(W 129)/\after=allocated m base size/\
 U base+U size<=Z.of_nat(List.length(words m(tier0 136)))/\
 U(readWord after(tier0 1)(W 129))=U base+U size/\
 words after(tier0 136)=words m(tier0 136)/\
 (forall array address,array<>tier0 1\/address<>W 129->
  readWord after array address=readWord m array address)/\
 AguaL.bytes after=AguaL.bytes m/\globals after=globals m.
Local Opaque U W add sub readWord.
Theorem geometry m base size:
 PoolSmall m->U base<=U(len64 m(tier0 136))->
 U size<=U(sub(len64 m(tier0 136))base)->
 U base+U size<=Z.of_nat(List.length(words m(tier0 136)))/\
 U(add base size)=U base+U size.
Proof.
 intros Small BaseRoom SizeRoom;unfold PoolSmall in Small.
 assert(Length:U(len64 m(tier0 136))=Z.of_nat(List.length(words m(tier0 136)))).
 { unfold len64;rewrite U_W;apply Z.mod_small;lia. }
 rewrite Length in BaseRoom.
 assert(Remaining:U(sub(len64 m(tier0 136))base)=Z.of_nat(List.length(words m(tier0 136)))-U base).
 { rewrite sub_unsigned,Length;apply Z.mod_small;pose proof(U_range base);lia. }
 rewrite Remaining in SizeRoom;split;[lia|].
 rewrite add_unsigned;apply Z.mod_small;pose proof(U_range base);pose proof(U_range size);lia.
Qed.
Theorem frame m base size:
 words(allocated m base size)(tier0 136)=words m(tier0 136)/\
 (forall array address,array<>tier0 1\/address<>W 129->
  readWord(allocated m base size)array address=readWord m array address)/\
 AguaL.bytes(allocated m base size)=AguaL.bytes m/\
 globals(allocated m base size)=globals m.
Proof.
 split;[reflexivity|split;[|split;reflexivity]].
 intros array address[Other|Other];unfold allocated.
 - apply read_word_set64_other;exact Other.
 - rewrite read_word_set64.
   rewrite(proj2(eqb_false(W 129)address)ltac:(congruence)),!Bool.andb_false_r;reflexivity.
Qed.
Theorem meaning p fuel name s size values final:
 lookup p name=Some allocFunction->PoolSmall(heap s)->
 invoke p(exec p fuel)name[size]s=Ok(values,final)->
 locals final=locals s/\exists base,values=[base]/\Outcome(heap s)size base(heap final).
Proof.
 intros Lookup Small Run.
 destruct(AguaLErecAlloc.execution p fuel name s size values final Lookup Run)
  as(Locals & base & Values & Load & BaseRoom & SizeRoom & Bound & Heap).
 pose proof(front_id_ld64(heap s)(tier0 1)(W 129)base Load)as Header.
 destruct(geometry(heap s)base size Small BaseRoom SizeRoom)as[Room Top].
 assert(Count:readWord(allocated(heap s)base size)(tier0 1)(W 129)=add base size).
 { unfold allocated;apply read_word_here;exact Bound. }
 split;[exact Locals|exists base;split;[exact Values|]].
 unfold Outcome;rewrite Heap;split;[symmetry;exact Header|split;[reflexivity|]].
 split;[exact Room|split;[rewrite Count;exact Top|apply frame]].
Qed.
End AguaLErecAllocMeaning.
Print Assumptions AguaLErecAllocMeaning.meaning.
