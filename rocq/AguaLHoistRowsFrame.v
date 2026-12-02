(** Source row handles remain unchanged while ordered output writes fill
    the separately allocated result slice. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPinVectorWrites
 AguaLHoistEmissionFrame AguaLHoistCopyRows AguaLHoistBucketOutputFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLPinVectorWrites AguaLHoistEmissionFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistRowsFrame.
Local Opaque U W add readWord set64.
Theorem rows out offset values before after order size entries:
 Writes out offset values before after->U out+Z.of_nat(offset+List.length values)<=wordModulus->
 U order+Z.of_nat size<=U out->Forall(fun position=>(position<size)%nat)entries->
 AguaLHoistCopyRows.rows after order entries=AguaLHoistCopyRows.rows before order entries.
Proof.
 intros Written Small Separate Bounds;unfold AguaLHoistCopyRows.rows;apply map_ext_in;intros position Member.
 apply(AguaLHoistBucketOutputFrame.writes_before out offset values before after Written Small).
 apply(input_address order out size position Separate);rewrite Forall_forall in Bounds;exact(Bounds position Member).
Qed.
Theorem capacity out offset values before after size:
 Writes out offset values before after->Capacity before out size->Capacity after out size.
Proof.
 intros Written[Small Room];split;[exact Small|rewrite(AguaLHoistBucketOutputFrame.writes_sizes out offset values before after Written);exact Room].
Qed.
End AguaLHoistRowsFrame.
Print Assumptions AguaLHoistRowsFrame.rows.
