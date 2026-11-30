(** Ordered output words refer to the exact selected original constructor
    records, retaining duplicates and the original last-match selection. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory ScanTypes AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorVector AguaLFrontInductiveMapSource AguaLFrontInductiveOrderMemory.
Import ListNotations X64Words AguaL AguaLArenaMemory ScanTypes AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorVector AguaLFrontInductiveMapSource AguaLFrontInductiveOrderMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveOrderResult.
Definition CtorPointer base(records:list IndCtorRec)pointer record:=exists index,pointer=ctorAddress base index/\nth_error records index=Some record.
Theorem ordered_pointer_at m output base records words ordered index record:
 OrderPrefix m output words->Forall2(CtorPointer base records)words ordered->nth_error ordered index=Some record->
 CtorPointer base records(readWord m(tier0 71)(add output(W(Z.of_nat index))))record.
Proof.
 intros Prefix Pointers Found;destruct(paired_right_nth _ _ _ Pointers index record Found)as[pointer[At Meaning]].
 rewrite(Prefix index pointer At);exact Meaning.
Qed.
Theorem ordered_record_at m output base records words ordered index record:
 CtorVector m base records->OrderPrefix m output words->Forall2(CtorPointer base records)words ordered->nth_error ordered index=Some record->
 RecordOwned m(readWord m(tier0 71)(add output(W(Z.of_nat index))))(W 10)/\
 CtorStored m(readWord m(tier0 71)(add output(W(Z.of_nat index))))record.
Proof.
 intros Records Prefix Pointers Found.
 destruct(ordered_pointer_at m output base records words ordered index record Prefix Pointers Found)as[selected[Pointer Record]].
 rewrite Pointer;apply Records;exact Record.
Qed.
End AguaLFrontInductiveOrderResult.
Print Assumptions AguaLFrontInductiveOrderResult.ordered_record_at.
