(** The exact vector span places every type-object after its parent block.
    Parent pointer/count publication therefore preserves the complete vector. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveTypeVector AguaLFrontInductiveTypeRecordOutside.
Import ListNotations X64Words AguaL AguaLArenaMemory
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveTypeVector AguaLFrontInductiveTypeRecordOutside.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeVectorOutside.
Local Opaque U W add.
Theorem type_vector_address A base(records:list A)index record:
 U base-1+11*Z.of_nat(List.length records)<wordModulus->nth_error records index=Some record->
 U(typeAddress base index)=U base+11*Z.of_nat index.
Proof.
 intros Span Found;assert(Index:(index<List.length records)%nat)by(apply nth_error_Some;rewrite Found;discriminate).
 unfold typeAddress;rewrite U_W;apply Z.mod_small;pose proof(U_range base);lia.
Qed.
Theorem type_vector_record_outside m final parent size base records:
 RecordPreserved m final parent size->TypeVector m base records->
 U parent+U size<=U base->U base-1+11*Z.of_nat(List.length records)<wordModulus->TypeVector final base records.
Proof.
 intros Preserved Vector Separate Span index record Found;destruct(Vector index record Found)as[Owned Stored].
 apply(type_record_outside m final parent size(typeAddress base index)record Preserved Owned Stored).
 rewrite(type_vector_address _ base records index record Span Found);lia.
Qed.
End AguaLFrontInductiveTypeVectorOutside.
Print Assumptions AguaLFrontInductiveTypeVectorOutside.type_vector_record_outside.
