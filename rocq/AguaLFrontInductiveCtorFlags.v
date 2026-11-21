(** The original constructor-list initializer supplies both zero presence
    flags from its real checked writes, preserving the allocated record. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveObjectFlagsOwned AguaLFrontInductiveObjectListFlags AguaLFrontInductiveFieldAllocCode AguaLFrontInductiveSizeCode
 AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorSourceEntry.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveObjectFlagsOwned AguaLFrontInductiveObjectListFlags AguaLFrontInductiveFieldAllocCode AguaLFrontInductiveSizeCode
 AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorSourceEntry.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorFlags.
Local Opaque U W add.
Theorem ctor_flags_initial m base:RecordOwned m base(W 10)->
 let final:=indObjectFlagsMemory m(W 1)base in
 RecordPreserved m final base(W 10)/\
 readWord final(tier0 70)(add base(W 6))=W 0/\readWord final(tier0 70)(add base(W 8))=W 0/\
 CtorSeen final base 0 initialCtor.
Proof.
 intros[Ready Block];cbn zeta.
 destruct(ind_object_flags_owned m(W 1)base Ready Block)as[FinalReady[FinalBlock[Header[Frame[Outside Flags]]]]].
 change(indFieldAllocArray(W 1))with 70%nat in *;change(indSizeValue(W 1))with(W 10)in *.
 destruct(Flags eq_refl)as[First Second].
 split;[constructor;[split;assumption|exact Header|exact Frame|exact Outside]|].
 split;[exact First|split;[exact Second|]].
 apply ctor_seen_empty;[reflexivity|reflexivity|exact First|exact Second].
Qed.
End AguaLFrontInductiveCtorFlags.
Print Assumptions AguaLFrontInductiveCtorFlags.ctor_flags_initial.
