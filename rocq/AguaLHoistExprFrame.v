(** Hoist mutations retain complete physical expression views, including
    literal pools and both persistent and scratch constructor records. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaHandleFields
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame AguaLArenaPool
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprReadFrame AguaLHoistFrame.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaHandleFields
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame AguaLArenaPool
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprReadFrame AguaLHoistFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistExprFrame.
Local Opaque U W count.
Theorem pool m final:HoistFrame m final->forall address,poolRead final address=poolRead m address.
Proof.
 intros Frame address;unfold poolRead,readWord;rewrite(hoist_frame_arrays _ _ Frame(tierA 0(poolTier address)));[reflexivity|cbn[arr tierA];lia|intro Same;apply(f_equal arr)in Same;discriminate].
Qed.
Theorem observed graph m final:HoistFrame m final->ExprObserved graph m->ExprObserved graph final.
Proof.
 intros Frame Before;apply(expr_observed_read_frame graph m final);[intro c;apply AguaLHoistFrame.store;exact Frame|apply pool;exact Frame|exact Before].
Qed.
Theorem record c m final t i:HoistFrame m final->U t<2->physicalExprRecord c final t i=physicalExprRecord c m t i.
Proof.
 intros Frame Tier;unfold physicalExprRecord;rewrite(read_frame_count _ _ _(AguaLHoistFrame.store c m final Frame)t Tier).
 rewrite(expr_fields_read_frame c m final(AguaLHoistFrame.store c m final Frame)(pool m final Frame)t i);reflexivity.
Qed.
Theorem physical m final h:HoistFrame m final->physicalExprView final h=physicalExprView m h.
Proof.
 intro Frame;unfold physicalExprView;rewrite(hoist_frame_low _ _ Frame(W 1))by(vm_compute;reflexivity).
 assert(Tier:U(W(tier(@decode ExprKind h)))<2).
 { pose proof(handle_tier_bound ExprKind(decode h))as Bound;rewrite U_W,Z.mod_small;[exact(proj2 Bound)|unfold wordModulus;lia]. }
 destruct(U h<?hmodulus);[|reflexivity].
 destruct((tier(@decode ExprKind h)=?0)||negb(eqb(readWord m(tier0 1)(W 1))(W 0)));[|reflexivity].
 destruct(isWide(@decode ExprKind h));[apply record;assumption|].
 unfold physicalExprNarrow;repeat rewrite(record _ m final _ _ Frame Tier);reflexivity.
Qed.
End AguaLHoistExprFrame.
Print Assumptions AguaLHoistExprFrame.physical.
