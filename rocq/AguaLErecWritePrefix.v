(** Source-only draft. Ordered EREC writes retain all earlier pool words.
    A caller must separately establish that its live records are earlier. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLDlpCopy.
From ConLeche Require Import AguaLDlpCopyWords.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLDlpCopy AguaLDlpCopyWords.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLErecWritePrefix.
Local Opaque U W add readWord set64.
Theorem source_length m source count:List.length(sourceWords m source count)=count.
Proof. revert source;induction count;intro source;cbn[sourceWords List.length];[reflexivity|rewrite IHcount;reflexivity]. Qed.
Theorem other_array values m base array query:array<>tier0 136->
 readWord(writeWords m base values)array query=readWord m array query.
Proof.
 revert m base;induction values as[|value rest IH];intros m base Different;[reflexivity|].
 cbn[writeWords];rewrite IH by exact Different;apply read_word_set64_other;exact Different.
Qed.
Theorem earlier values m base query:
 U base+Z.of_nat(List.length values)<wordModulus->U query<U base->
 readWord(writeWords m base values)(tier0 136)query=readWord m(tier0 136)query.
Proof.
 revert m base;induction values as[|value rest IH];intros m base Small Before;[reflexivity|].
 cbn[List.length]in Small;rewrite Nat2Z.inj_succ in Small.
 assert(Next:U(add base(W 1))=U base+1).
 { rewrite add_unsigned;change((U base+1)mod wordModulus=U base+1).
   apply Z.mod_small;pose proof(U_range base);lia. }
 cbn[writeWords];rewrite IH.
 - apply read_word_set64_index;intro Same;apply(f_equal U)in Same;lia.
 - rewrite Next;lia.
 - rewrite Next;lia.
Qed.
Theorem executed_copy_prefix p fuel name s destination source amount values final query:
 lookup p name=Some(copyFunction name)->
 invoke p(exec p fuel)name[destination;source;amount]s=Ok(values,final)->
 U destination+U amount<wordModulus->U query<U destination->
 readWord(heap final)(tier0 136)query=readWord(heap s)(tier0 136)query.
Proof.
 intros Lookup Run Small Before.
 destruct(execution_words p fuel name s destination source amount values final Lookup Run)as[Values[Locals Heap]].
 rewrite Heap;apply earlier;[rewrite source_length,Z2Nat.id by exact(proj1(U_range amount));exact Small|exact Before].
Qed.
Theorem executed_copy_frame p fuel name s destination source amount values final array query:
 lookup p name=Some(copyFunction name)->
 invoke p(exec p fuel)name[destination;source;amount]s=Ok(values,final)->array<>tier0 136->
 readWord(heap final)array query=readWord(heap s)array query.
Proof.
 intros Lookup Run Different.
 destruct(execution_words p fuel name s destination source amount values final Lookup Run)as[Values[Locals Heap]].
 rewrite Heap;apply other_array;exact Different.
Qed.
End AguaLErecWritePrefix.
Print Assumptions AguaLErecWritePrefix.executed_copy_prefix.
