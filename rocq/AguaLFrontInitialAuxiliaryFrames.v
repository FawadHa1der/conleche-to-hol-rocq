(** The actual front_init nullary constructors and name/level ID writes
    preserve all auxiliary constant/list/literal resources of expression input. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
 AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaConstructorReadFrame
 AguaLFrontIdFrame AguaLFrontSevenAuxiliaryFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
 AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaConstructorReadFrame
 AguaLFrontIdFrame AguaLFrontSevenAuxiliaryFrame.
Unset Implicit Arguments.
Module AguaLFrontInitialAuxiliaryFrames.
Theorem nullary_auxiliary_frame c m final:(c=CAnon \/c=CZero)->ConstructorFrame c m final->SevenAuxiliaryFrame m final.
Proof.
 intros Which Frame;constructor.
 - intros d Other;apply constructor_read_frame with(c:=c);[destruct Which as[->| ->];destruct Other as[->|[->|[->| ->]]];discriminate|exact Frame].
 - intros a WhichArray;apply(frame_arrays _ _ _ _ _ Frame).
   + destruct WhichArray as[H|[H|[H|H]]];rewrite H;destruct Which as[->| ->];discriminate.
   + destruct WhichArray as[H|[H|[H|H]]];rewrite H;destruct Which as[->| ->];discriminate.
   + intro E;apply(f_equal arr)in E;cbn[arr tier0]in E;destruct WhichArray as[H|[H|[H|H]]];congruence.
 - exact(protected_pool_top c _ _ Frame).
Qed.
Theorem front_id_auxiliary_frame m final:FrontIdFrame m final->SevenAuxiliaryFrame m final.
Proof.
 intro Frame;constructor.
 - intros c _;exact(front_id_store_frame c _ _ Frame).
 - intros a Which;apply(front_id_arrays _ _ Frame).
   + destruct Which as[H|[H|[H|H]]];unfold FrontIdArray;rewrite H;cbn[In];intuition discriminate.
   + intro E;apply(f_equal arr)in E;cbn[arr tier0]in E;destruct Which as[H|[H|[H|H]]];congruence.
 - unfold poolTop;apply(front_id_control _ _ Frame);unfold FrontIdCounter;cbn[In];intuition discriminate.
Qed.
End AguaLFrontInitialAuxiliaryFrames.
Print Assumptions AguaLFrontInitialAuxiliaryFrames.nullary_auxiliary_frame.
Print Assumptions AguaLFrontInitialAuxiliaryFrames.front_id_auxiliary_frame.
