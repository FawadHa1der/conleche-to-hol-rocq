(** Exact unchanged resources of the seven earlier expression constructors:
    constant/list/literal/name stores, list/constant metadata and arena pool. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
 AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaStoreReadFrame AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame
 AguaLArenaExprPackedUpdate AguaLArenaTripleExprLayout AguaLMkPackedLayout AguaLMetadataTripleReadFrame
 AguaLFrontExprIdFrame AguaLFrontExprIdListFrame AguaLFrontBasicLineFrame AguaLFrontTripleLineFrame AguaLFrontSevenLineFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
 AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaStoreReadFrame AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame
 AguaLArenaExprPackedUpdate AguaLArenaTripleExprLayout AguaLMkPackedLayout AguaLMetadataTripleReadFrame
 AguaLFrontExprIdFrame AguaLFrontExprIdListFrame AguaLFrontBasicLineFrame AguaLFrontTripleLineFrame AguaLFrontSevenLineFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSevenAuxiliaryFrame.
Definition AuxiliaryConstructor c:=c=CLit \/c=CConst \/c=CLevels \/c=CStr.
Record SevenAuxiliaryFrame m final:Prop:={
 auxiliary_store:forall c,AuxiliaryConstructor c->StoreReadFrame(constructorSchema c)m final;
 auxiliary_arrays:forall a,arr a=0%nat \/arr a=58%nat \/arr a=60%nat \/arr a=62%nat->words final a=words m a;
 auxiliary_top:poolTop final=poolTop m
}.
Inductive sevenStoreKind:=AuxBvar|AuxSort|AuxPacked(k:packedExprKind)|AuxTriple(k:tripleExprKind).
Definition sevenStoreConstructor k:=match k with AuxBvar=>CBVar|AuxSort=>CSort|AuxPacked k=>packedExprConstructor k|AuxTriple k=>tripleExprConstructor k end.
Definition sevenStoreColumn k:=match k with AuxBvar=>59%nat|AuxSort=>59%nat|AuxPacked k=>packedMetadataColumn k|AuxTriple k=>tripleMetadataColumn k end.
Theorem seven_store_auxiliary k m final:ExtraConstructorFrame(sevenStoreConstructor k)(sevenStoreColumn k)m final->SevenAuxiliaryFrame m final.
Proof.
 intro Frame;constructor.
 - intros c Which;apply extra_store_read_frame with(c:=sevenStoreConstructor k)(col:=sevenStoreColumn k);try exact Frame;
   destruct Which as[H|[H|[H|H]]];subst c;destruct k as[| |k|k];try destruct k;discriminate.
 - intros a Which;apply(extra_arrays _ _ _ _ Frame).
   + destruct Which as[H|[H|[H|H]]];rewrite H;destruct k as[| |k|k];try destruct k;discriminate.
   + destruct Which as[H|[H|[H|H]]];rewrite H;destruct k as[| |k|k];try destruct k;discriminate.
   + destruct Which as[H|[H|[H|H]]];rewrite H;destruct k as[| |k|k];try destruct k;discriminate.
   + intro E;apply(f_equal arr)in E;cbn[arr tier0]in E;destruct Which as[H|[H|[H|H]]];congruence.
 - unfold poolTop;apply(extra_control _ _ _ _ Frame);destruct k as[| |k|k];try destruct k;discriminate.
Qed.
Theorem bvar_extra_auxiliary m final:ConstructorFrame CBVar m final->ExtraConstructorFrame CBVar 59 m final.
Proof.
 intro Frame;constructor.
 - intros a Col Rec Slot Ctl;apply(frame_arrays _ _ _ _ _ Frame);assumption.
 - intros i A B;apply(frame_control _ _ _ _ _ Frame);assumption.
 - apply(frame_sizes _ _ _ _ _ Frame).
Qed.
Theorem expr_id_auxiliary m final:FrontExprIdFrame m final->SevenAuxiliaryFrame m final.
Proof.
 intro Frame;constructor.
 - intros c _;exact(front_expr_id_store_frame c _ _ Frame).
 - intros a Which;apply(expr_id_nonfront_array m final a Frame);
   first[destruct Which as[H|[H|[H|H]]];congruence
   |intro E;apply(f_equal arr)in E;cbn[arr tier0]in E;destruct Which as[H|[H|[H|H]]];congruence].
 - exact(expr_id_pool_top _ _ Frame).
Qed.
Theorem auxiliary_frame_trans m middle final:SevenAuxiliaryFrame m middle->SevenAuxiliaryFrame middle final->SevenAuxiliaryFrame m final.
Proof.
 intros[A B C][D E F];constructor.
 - intros c Which;destruct(A c Which)as[A0 A1 A2 A3 A4];destruct(D c Which)as[D0 D1 D2 D3 D4];constructor.
   + now rewrite D0,A0.
   + now rewrite D1,A1.
   + now rewrite D2,A2.
   + intros t Tier;now rewrite(D3 t Tier),(A3 t Tier).
   + intro t;destruct(A4 t)as[AP AS];destruct(D4 t)as[DP DS];split;congruence.
 - intros a Which;now rewrite(E a Which),(B a Which).
 - now rewrite F,C.
Qed.
Theorem seven_line_auxiliary m final:SevenLineFrame m final->SevenAuxiliaryFrame m final.
Proof.
 intros[[built[Constructor Id]]|[kind[built[Constructor Id]]]];
 apply auxiliary_frame_trans with(middle:=built);try(apply expr_id_auxiliary;exact Id).
 - destruct Constructor as[Frame|[Frame|[k Frame]]].
   + apply(seven_store_auxiliary AuxBvar);apply bvar_extra_auxiliary;exact Frame.
   + apply(seven_store_auxiliary AuxSort);exact Frame.
   + apply(seven_store_auxiliary(AuxPacked k));exact Frame.
 - apply(seven_store_auxiliary(AuxTriple kind));exact Constructor.
Qed.
End AguaLFrontSevenAuxiliaryFrame.
Print Assumptions AguaLFrontSevenAuxiliaryFrame.seven_line_auxiliary.
