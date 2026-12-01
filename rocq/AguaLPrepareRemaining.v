(** Source remaining-stream equations at the physical suffix cursor. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLPrepareIndexedRows
 AguaLPrepareSourcePick AguaLPrepareUsedMeaning AguaLPrepareCandidateMeaning.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLPrepareIndexedRows AguaLPrepareSourcePick
 AguaLPrepareUsedMeaning AguaLPrepareCandidateMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepareRemaining.
Theorem nil m used first:preparationRemaining m used first[]=(@nil Declaration).
Proof. reflexivity. Qed.
Theorem cons m used first head rest:
 preparationRemaining m used first(head::rest)=
 if preparationUsed m used first then preparationRemaining m used(Datatypes.S first)rest
 else head::preparationRemaining m used(Datatypes.S first)rest.
Proof. unfold preparationRemaining,unusedRows;cbn[indexedRows filter map fst snd];destruct(preparationUsed m used first);reflexivity. Qed.
Theorem index_word index first:U index=Z.of_nat first->W(Z.of_nat first)=index.
Proof. intro Index;rewrite<-Index;apply W_U. Qed.
Theorem keep m used index first:U index=Z.of_nat first->
 negb(preparationUsed m used first)=(U(readWord m(tier0 200)(add used index))=?0).
Proof. intro Index;unfold preparationUsed;rewrite(index_word index first Index),negb_involutive;unfold X64Words.eqb;reflexivity. Qed.
End AguaLPrepareRemaining.
Print Assumptions AguaLPrepareRemaining.keep.
