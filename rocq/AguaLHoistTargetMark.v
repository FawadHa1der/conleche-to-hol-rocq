(** The actual target write realizes the exact source list mark after
    accounting for disjoint stack storage and full-width source positions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import SourceHoistWalk SourceHoistMarkLookup X64Words AguaL AguaLArenaMemory
 AguaLPrepFrontWriteMeaning AguaLPrepareUsedMeaning AguaLHoistSourceIndex AguaLHoistIndexWords AguaLHoistTargetArray AguaLHoistNoteMemory.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLPrepFrontWriteMeaning AguaLPrepareUsedMeaning
 AguaLHoistSourceIndex AguaLHoistIndexWords AguaLHoistTargetArray AguaLHoistNoteMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistTargetMark.
Local Opaque U W add sub set64 readWord.
Theorem target_mark m base stack total cursor chosen index target:
 PreparationWorkspace m base stack total->U total=Z.of_nat(List.length target)->U cursor<U total->
 (chosen<List.length target)%nat->(index<List.length target)%nat->TargetArray m base target->
 TargetArray(noteWrite m base stack cursor(W(Z.of_nat chosen))(indexWord index))base(SourceHoistWalk.mark chosen index target).
Proof.
 intros Geometry Total Cursor Chosen Index Cells query slot Found.
 assert(Query:(query<List.length target)%nat).
 { rewrite <-SourceHoistWalk.mark_length with(k:=chosen)(i:=index);apply nth_error_Some;rewrite Found;discriminate. }
 assert(ChosenValue:U(W(Z.of_nat chosen))=Z.of_nat chosen)by(apply(preparation_index_unsigned total chosen);lia).
 assert(QueryValue:U(W(Z.of_nat query))=Z.of_nat query)by(apply(preparation_index_unsigned total query);lia).
 assert(WordEqual:X64Words.eqb(W(Z.of_nat query))(W(Z.of_nat chosen))=Nat.eqb query chosen).
 { rewrite(preparation_index_same total query(W(Z.of_nat chosen)))by(rewrite ?ChosenValue;lia);rewrite ChosenValue,Nat2Z.id;reflexivity. }
 rewrite(note_write_target m base stack total cursor(W(Z.of_nat chosen))(indexWord index)(W(Z.of_nat query))Geometry Cursor
   ltac:(rewrite ChosenValue;lia)ltac:(rewrite QueryValue;lia)),WordEqual.
 destruct(Nat.eqb query chosen)eqn:Equal.
 - apply Nat.eqb_eq in Equal;subst query;rewrite(SourceHoistMarkLookup.mark_at target chosen index Chosen)in Found;injection Found as Same;subst slot.
   cbn[targetCode];apply(encoded_unsigned(List.length target)index Index);rewrite <-Total;exact(proj2(U_range total)).
 - apply Nat.eqb_neq in Equal;rewrite(SourceHoistMarkLookup.mark_other target chosen index query Equal)in Found;exact(Cells query slot Found).
Qed.
End AguaLHoistTargetMark.
Print Assumptions AguaLHoistTargetMark.target_mark.
