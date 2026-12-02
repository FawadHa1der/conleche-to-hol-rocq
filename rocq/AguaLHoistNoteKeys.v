(** Names passed to hoist_note come from actual packed low fields. Their
    32-bit physical range excludes the 64-bit sparse-table tombstone. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoRelation AguaLArenaPackKey AguaLArenaPairFields
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLHoistExprPayload.
Import X64Words AguaL AguaLArenaMemoRelation AguaLArenaPackKey AguaLArenaPairFields
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLHoistExprPayload.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistNoteKeys.
Theorem low_allowed packed:keyLow packed<>tombstone.
Proof.
 pose proof(key_low_bound packed)as Bound;intro Same;rewrite Same in Bound.
 change(18446744073709551615<4294967296)in Bound;lia.
Qed.
Theorem constant m key name levels:physicalExprView m key=Some(NodeConst name levels)->name<>tombstone.
Proof.
 intro View;pose proof(proj2(physical_payload m key(NodeConst name levels)View))as Payload.
 cbn[recordPayload]in Payload;rewrite <-(proj1 Payload);apply low_allowed.
Qed.
Theorem projection m key name index child:physicalExprView m key=Some(NodeProj name index child)->name<>tombstone.
Proof.
 intro View;pose proof(proj2(physical_payload m key(NodeProj name index child)View))as Payload.
 cbn[recordPayload]in Payload;rewrite <-(proj1 Payload);apply low_allowed.
Qed.
End AguaLHoistNoteKeys.
Print Assumptions AguaLHoistNoteKeys.constant.
Print Assumptions AguaLHoistNoteKeys.projection.
