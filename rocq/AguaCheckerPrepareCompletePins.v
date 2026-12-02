From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax SourcePreparation X64Words AguaL AguaLArenaMemory AguaLArenaNameGraphExtension
 AguaLArenaNameLevelState AguaLFrontEightSourceState AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena
 AguaLPrepareInitialState AguaLPrepareHoistFrame AguaLPrepFrontWriteMeaning AguaLArenaMemoLayout AguaLHoistMemoRelation
 AguaLHoistSeenMeaning AguaLRomNamesPins AguaLAllocationFrame AguaCheckerReservedNameValues AguaCheckerPreparePreludeHead
 AguaCheckerPrepareWorkspaceRetained AguaCheckerPrepareFrontRestPublished AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameGraphExtension AguaLArenaNameLevelState AguaLFrontEightSourceState
 AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLPrepFrontWriteMeaning AguaLArenaMemoLayout
 AguaLHoistMemoRelation AguaLHoistSeenMeaning AguaLRomNamesPins AguaLAllocationFrame.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
From ConLeche Require Import AguaLRomNamesReadFrame AguaCheckerPrepareReservedFrame AguaCheckerPrepareCompleteSource.
Theorem checker_prepare_complete_pins names levels lists graph persistent scratch handles nameHandles levelHandles raw
 (prefix suffix:list Declaration) oldNameTable table seen fuel s values final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->ParamReady(heap s)->
 FullDeclarationArena levels(heap s)(prefix++suffix)->readWord(heap s)(tier0 1)(W 1)=W 0->
 U(readWord(heap s)(tier0 1)(W 240))=Z.of_nat(List.length prefix)->
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)oldNameTable->
 HoistSparseRelation(MemoSchema 75(W 73))(heap s)table->SeenMeaning table seen->
 NamesPinned(heap s)(W 1)checkerReservedPrimaryNames->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"prepare_prelude"[]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\exists names',NameViewsExtend names names'/\
 TenSourceState names' levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 ParamReady(heap final)/\FullDeclarationArena levels(heap final)(SourcePreparation.prepare prefix suffix)/\
 readWord(heap final)(tier0 1)(W 1)=W 0/\NamesPinned(heap final)(W 1)checkerReservedPrimaryNames.
Proof.
 intros SourceState Params Arena Flag Prefix NameTable SeenTable SeenMean Pins Run.
 destruct(checker_prepare_complete_source names levels lists graph persistent scratch handles nameHandles levelHandles raw prefix suffix
  oldNameTable table seen fuel s values final SourceState Params Arena Flag Prefix NameTable SeenTable SeenMean Pins Run)
  as[Values[Locals[names'[Views[State[Ready Rows]]]]]].
 destruct(checker_prepare_reserved_frame fuel s values final Run)as[PinWords FlagRead].
 split;[exact Values|split;[exact Locals|]].
 exists names';split;[exact Views|split;[exact State|split;[exact Ready|split;[exact Rows|split]]]].
 - rewrite FlagRead;exact Flag.
 - exact(AguaLRomNamesReadFrame.ordered names names' levels levels(heap s)(heap final)(W 1)checkerReservedPrimaryNames
   (eight_shared _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ SourceState))
   (eight_shared _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ State))Views PinWords Pins).
Qed.
Print Assumptions checker_prepare_complete_pins.
