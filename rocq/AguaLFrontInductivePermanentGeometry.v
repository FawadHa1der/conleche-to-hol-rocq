(** Allocated permanent records split into real nonwrapping subrecords and
    remain owned when the shared parameter allocator extends the arena. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontParamPutRoom
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontParamPutRoom
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductivePermanentGeometry.
Local Opaque U W add.
Theorem permanent_owned_growth m final base size:
 PermanentOwned m base size->ParamReady final->
 U(readWord m(tier0 68)(W 0))<=U(readWord final(tier0 68)(W 0))->PermanentOwned final base size.
Proof. intros[Ready Block]After Growth;split;[exact After|eapply work_block_header_growth;[exact Block|exact Growth]]. Qed.
Theorem permanent_subblock m base size offset width:
 PermanentOwned m base size->U offset<U size->U offset+U width<=U size->
 PermanentOwned m(add base offset)width.
Proof.
 intros[Ready Block]Offset Fit;split;[exact Ready|].
 pose proof(proj1(work_block_address m 68 base size offset Ready Block Offset))as Address.
 unfold WorkBlock in *;rewrite Address;pose proof(U_range offset);lia.
Qed.
Theorem permanent_allocated m final base size:
 ParamReady final->U base=U(readWord m(tier0 68)(W 0))+1->
 U(readWord final(tier0 68)(W 0))=U(readWord m(tier0 68)(W 0))+U size->PermanentOwned final base size.
Proof. intros Ready Base Header;split;[exact Ready|eapply work_block_allocated;[exact Base|exact Header]]. Qed.
End AguaLFrontInductivePermanentGeometry.
Print Assumptions AguaLFrontInductivePermanentGeometry.permanent_subblock.
