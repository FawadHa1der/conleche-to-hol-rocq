(** List-workspace growth preserves the actual complete frontend stores,
    including all finite source-name and expression readbacks. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaL AguaLWordStoreFrame AguaLFrontTenSourceState
 AguaLFrontInductiveFieldStoreFrame AguaLFrontInductiveScratchFrame AguaLFrontInductiveScratchState.
Import ListNotations X64Words AguaL AguaLWordStoreFrame AguaLFrontTenSourceState
 AguaLFrontInductiveFieldStoreFrame AguaLFrontInductiveScratchFrame AguaLFrontInductiveScratchState.
Unset Implicit Arguments.
Module AguaLFrontInductiveMapState.
Theorem map_source_state names levels lists graph persistent scratch m final handles nameHandles levelHandles raw:
 WordStoreFrame[71]%nat m final->TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw.
Proof.
 intros Frame State;eapply inductive_scratch_source_state;try exact State;try reflexivity.
 apply(word_store_widen[71]%nat[70;71]%nat m final);[cbn;intuition|exact Frame].
Qed.
End AguaLFrontInductiveMapState.
Print Assumptions AguaLFrontInductiveMapState.map_source_state.
