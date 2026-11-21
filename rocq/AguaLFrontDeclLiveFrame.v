(** A declaration append preserves the allocated parameter-slice bound
    together with full row meaning when the vector array is unchanged. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontParamSlice AguaLFrontDeclRowMeaning AguaLFrontDeclRowFrame AguaLFrontDeclRowLifetime.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontParamSlice AguaLFrontDeclRowMeaning AguaLFrontDeclRowFrame AguaLFrontDeclRowLifetime.
Unset Implicit Arguments.
Module AguaLFrontDeclLiveFrame.
Theorem live_declaration_words_frame names levels lists graph persistent scratch m final handles nameHandles levelHandles raw values declaration:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 words final(tier0 68)=words m(tier0 68)->
 LiveDeclarationWords levels m values declaration->LiveDeclarationWords levels final values declaration.
Proof.
 intros Before After Array[Meaning Slice];split.
 - exact(declaration_words_frame names levels lists graph persistent scratch m final handles nameHandles levelHandles raw values declaration Before After Array Meaning).
 - unfold ParamSlice,readWord in *;rewrite Array;exact Slice.
Qed.
End AguaLFrontDeclLiveFrame.
Print Assumptions AguaLFrontDeclLiveFrame.live_declaration_words_frame.
