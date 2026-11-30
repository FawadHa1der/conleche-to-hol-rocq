(** Scratch closure follows from the concrete initialized flag and observed
    frontend stores; the graph does not supply an independent closure oracle. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLAbiInitialHeap AguaLPresizeTables AguaLArenaInitialStore
 AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores AguaLArenaNameLevelState
 AguaLFrontEightSourceState AguaLFrontTenSourceState.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLAbiInitialHeap AguaLPresizeTables AguaLArenaInitialStore
 AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores AguaLArenaNameLevelState
 AguaLFrontEightSourceState AguaLFrontTenSourceState.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontScratchClosed.
Theorem observed_name_scratch_closed names m:
 NameObserved names m->readWord m(tier0 1)(W 1)=W 0->nameScratchOpen names=false.
Proof. intros[Flag _]Zero;rewrite Zero,eqb_refl in Flag;cbn[negb]in Flag;congruence. Qed.
Theorem source_name_scratch_closed names levels lists graph persistent scratch m handles nameHandles levelHandles raw:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 readWord m(tier0 1)(W 1)=W 0->nameScratchOpen names=false.
Proof.
 intros State Zero;apply(observed_name_scratch_closed names m);[|exact Zero].
 exact(proj1(state_names _ _ _(eight_shared _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ State)))).
Qed.
Theorem presized_scratch_flag table input pins mode value:
 readWord(presizeTablesMem(setGlobal(initialHeap table input pins)mode value)243 5 28 30)(tier0 1)(W 1)=W 0.
Proof. unfold initialHeap;apply presized_read_untouched,control_outside;discriminate. Qed.
End AguaLFrontScratchClosed.
Print Assumptions AguaLFrontScratchClosed.source_name_scratch_closed.
