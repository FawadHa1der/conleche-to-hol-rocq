(** The exact vector span places every constructor-object after its parent block.
    Parent pointer/count publication therefore preserves the complete vector. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveCtorVector AguaLFrontInductiveCtorRecordOutside.
Import ListNotations X64Words AguaL AguaLArenaMemory
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveCtorVector AguaLFrontInductiveCtorRecordOutside.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorVectorOutside.
Local Opaque U W add.
Theorem ctor_vector_address A base(records:list A)index record:
 U base-1+10*Z.of_nat(List.length records)<wordModulus->nth_error records index=Some record->
 U(ctorAddress base index)=U base+10*Z.of_nat index.
Proof.
 intros Span Found;assert(Index:(index<List.length records)%nat)by(apply nth_error_Some;rewrite Found;discriminate).
 unfold ctorAddress;rewrite U_W;apply Z.mod_small;pose proof(U_range base);lia.
Qed.
Theorem ctor_vector_record_outside m final parent size base records:
 RecordPreserved m final parent size->CtorVector m base records->
 U parent+U size<=U base->U base-1+10*Z.of_nat(List.length records)<wordModulus->CtorVector final base records.
Proof.
 intros Preserved Vector Separate Span index record Found;destruct(Vector index record Found)as[Owned Stored].
 apply(ctor_record_outside m final parent size(ctorAddress base index)record Preserved Owned Stored).
 rewrite(ctor_vector_address _ base records index record Span Found);lia.
Qed.
End AguaLFrontInductiveCtorVectorOutside.
Print Assumptions AguaLFrontInductiveCtorVectorOutside.ctor_vector_record_outside.
