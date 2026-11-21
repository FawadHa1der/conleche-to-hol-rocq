(** The two actual checked field writes retain their distinct pointer and
    count values even at machine-word wrap boundaries. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecordValue
 AguaLFrontInductiveFieldPutCode AguaLFrontInductiveNListIdsMemory.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecordValue
 AguaLFrontInductiveFieldPutCode AguaLFrontInductiveNListIdsMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveNListIdsReadback.
Local Opaque U W add.
Lemma ind_word_successor_distinct value:add value(W 1)<>value.
Proof.
 intro Same;apply(f_equal U)in Same;rewrite add_unsigned in Same;change(U(W 1))with 1 in Same.
 pose proof(U_range value)as Range.
 destruct(Z_lt_ge_dec(U value+1)wordModulus)as[Before|Last].
 - rewrite Z.mod_small in Same by lia;lia.
 - assert(End:U value+1=wordModulus)by lia.
   rewrite End,Z.mod_same in Same by discriminate;unfold wordModulus in *;lia.
Qed.
Theorem ind_nlist_ids_fields_readback m kind base offset vector count:
 bound(add base offset)(words m(indFieldArray kind))=true->
 bound(add base(add offset(W 1)))(words(indFieldMemory m kind base offset vector)(indFieldArray kind))=true->
 readWord(indNListIdsMemory m kind base offset vector count)(indFieldArray kind)(add base offset)=vector/\
 readWord(indNListIdsMemory m kind base offset vector count)(indFieldArray kind)(add base(add offset(W 1)))=count.
Proof.
 intros Vector Count;unfold indNListIdsMemory,indFieldMemory;split.
 - rewrite read_word_set64_index.
   + apply read_word_here;exact Vector.
   + rewrite <-add_assoc;apply ind_word_successor_distinct.
 - apply read_word_here;exact Count.
Qed.
End AguaLFrontInductiveNListIdsReadback.
Print Assumptions AguaLFrontInductiveNListIdsReadback.ind_nlist_ids_fields_readback.
