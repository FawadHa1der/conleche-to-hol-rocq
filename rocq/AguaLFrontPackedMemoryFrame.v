(** All packed expression constructor paths preserve the same complete name
    and level stores; no new leaf reader or level interpretation is supplied. *)
From ConLeche Require Import AguaLArenaSchemas AguaLArenaNameLevelState AguaLArenaProtectedObservations
 AguaLArenaNameStoresProtected AguaLArenaLevelStoresProtected AguaLArenaExprPackedUpdate.
Import AguaLArenaSchemas AguaLArenaNameLevelState AguaLArenaProtectedObservations
 AguaLArenaNameStoresProtected AguaLArenaLevelStoresProtected AguaLArenaExprPackedUpdate.
Unset Implicit Arguments.
Module AguaLFrontPackedMemoryFrame.
Theorem packed_name_level_state k names levels m mf:
 ConstructorFrame(packedExprConstructor k)m mf->NameLevelState names levels m->NameLevelState names levels mf.
Proof.
 intros Frame[Names Levels Built];constructor.
 - eapply name_stores_protected with(c:=packedExprConstructor k)(m:=m);try exact Frame;try exact Names;destruct k;discriminate.
 - eapply level_stores_protected with(c:=packedExprConstructor k)(m:=m);try exact Frame;try exact Levels;destruct k;discriminate.
 - exact Built.
Qed.
End AguaLFrontPackedMemoryFrame.
Print Assumptions AguaLFrontPackedMemoryFrame.packed_name_level_state.
