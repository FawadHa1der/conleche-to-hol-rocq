(** Source-only draft: exact record writes retain control words and every
    EREC location below the newly reserved record. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLErecCiWrites.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLErecCiWrites.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLErecCiFrame.
Local Opaque U W add readWord set64.
Lemma other m pointer index kind slice amount array query :array<>tier0 136->
 readWord(ciMemory m pointer index kind slice amount)array query=readWord m array query.
Proof.
 intro Different;unfold ciMemory;repeat rewrite read_word_set64_other by exact Different;reflexivity.
Qed.
Lemma earlier m pointer index kind slice amount query :
 U pointer+8<wordModulus->U query<U pointer->
 readWord(ciMemory m pointer index kind slice amount)(tier0 136)query=readWord m(tier0 136)query.
Proof.
 intros Small Before;pose proof(U_range pointer)as PointerRange.
 assert(Address:forall offset,0<=offset<=7->U(add pointer(W offset))=U pointer+offset).
 { intros offset Range;rewrite add_unsigned,U_W.
   rewrite(Z.mod_small offset wordModulus)by lia;apply Z.mod_small;lia. }
 unfold ciMemory;repeat rewrite read_word_set64_index by
  (intro Equal;apply(f_equal U)in Equal;try rewrite Address in Equal by lia;lia).
 reflexivity.
Qed.
End AguaLErecCiFrame.
Print Assumptions AguaLErecCiFrame.earlier.
