(** The two allocation frontiers and subsequent zeroing preserve the complete
    frontend interpretation before source declaration selection starts. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontParamPutRoom
 AguaLFrontFullDeclarationArena AguaLFrontHighControlFrame AguaLFrontHighControlState AguaLFrontLowArrayFrame AguaLFrontLowArrayState.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontParamPutRoom
 AguaLFrontFullDeclarationArena AguaLFrontHighControlFrame AguaLFrontHighControlState AguaLFrontLowArrayFrame AguaLFrontLowArrayState.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepareInitialState.
Theorem source names levels lists graph persistent scratch m first allocated cleared handles nameHandles levelHandles raw declarations:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->ParamReady m->
 FullDeclarationArena levels m declarations->readWord m(tier0 1)(W 1)=W 0->
 HighControlFrame m first->HighControlFrame first allocated->LowArrayFrame allocated cleared->
 TenSourceState names levels lists graph persistent scratch cleared handles nameHandles levelHandles raw/\ParamReady cleared/\
 FullDeclarationArena levels cleared declarations/\readWord cleared(tier0 1)(W 1)=W 0/\
 fullDeclarationCount cleared=fullDeclarationCount m.
Proof.
 intros State Params Arena Flag One Two Zero.
 pose proof(high_control_source names levels lists graph persistent scratch m first handles nameHandles levelHandles raw State One)as First.
 pose proof(high_control_parameters _ _ One Params)as FirstParams.
 pose proof(high_control_declarations names levels lists graph persistent scratch m first handles nameHandles levelHandles raw declarations State One Params Arena)as FirstArena.
 pose proof(high_control_source names levels lists graph persistent scratch first allocated handles nameHandles levelHandles raw First Two)as Allocated.
 pose proof(high_control_parameters _ _ Two FirstParams)as AllocatedParams.
 pose proof(high_control_declarations names levels lists graph persistent scratch first allocated handles nameHandles levelHandles raw declarations First Two FirstParams FirstArena)as AllocatedArena.
 split;[exact(low_array_source names levels lists graph persistent scratch allocated cleared handles nameHandles levelHandles raw Allocated Zero)|split].
 - exact(low_array_parameters _ _ Zero AllocatedParams).
 - split;[exact(low_array_declarations names levels lists graph persistent scratch allocated cleared handles nameHandles levelHandles raw declarations Allocated Zero AllocatedParams AllocatedArena)|split].
   + rewrite(low_array_control _ _ Zero), (high_control_low _ _ Two),(high_control_low _ _ One)by(change(1<128);lia);exact Flag.
   + unfold fullDeclarationCount,readWord;rewrite(Zero(tier0 67))by(cbn[arr tier0];lia).
     rewrite(high_control_arrays _ _ Two(tier0 67)),(high_control_arrays _ _ One(tier0 67))by discriminate;reflexivity.
Qed.
End AguaLPrepareInitialState.
Print Assumptions AguaLPrepareInitialState.source.
