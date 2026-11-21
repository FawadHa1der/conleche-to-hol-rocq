(** The exact vector span places every recursor after its parent block.
    Parent pointer/count publication therefore preserves the complete vector. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRecVector AguaLFrontInductiveRecRecordOutside.
Import ListNotations X64Words AguaL AguaLArenaMemory
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRecVector AguaLFrontInductiveRecRecordOutside.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecVectorOutside.
Local Opaque U W add.
Theorem rec_vector_address A base(records:list A)index record:
 U base-1+11*Z.of_nat(List.length records)<wordModulus->nth_error records index=Some record->
 U(recAddress base index)=U base+11*Z.of_nat index.
Proof.
 intros Span Found;assert(Index:(index<List.length records)%nat)by(apply nth_error_Some;rewrite Found;discriminate).
 unfold recAddress;rewrite U_W;apply Z.mod_small;pose proof(U_range base);lia.
Qed.
Theorem rec_vector_record_outside m final parent size base records:
 RecordPreserved m final parent size->RecVector m base records->
 U parent+U size<=U base->U base-1+11*Z.of_nat(List.length records)<wordModulus->RecVector final base records.
Proof.
 intros Preserved Vector Separate Span index record Found;destruct(Vector index record Found)as[Owned Stored].
 apply(rec_record_outside m final parent size(recAddress base index)record Preserved Owned Stored).
 rewrite(rec_vector_address _ base records index record Span Found);lia.
Qed.
End AguaLFrontInductiveRecVectorOutside.
Print Assumptions AguaLFrontInductiveRecVectorOutside.rec_vector_record_outside.
