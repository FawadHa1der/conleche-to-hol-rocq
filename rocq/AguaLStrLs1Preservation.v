(** Compose the actual checked str_ls1 append with actual intern_ls. The
    incoming live-slice bounds justify old pool-backed graph observations;
    all post-state observations follow from execution. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix
 AguaLArenaNamePoolBounded AguaLArenaLiteralPoolBounded AguaLArenaNameLevelState
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListPoolBounded AguaLArenaExprObservation
 AguaLFrontStringWriteFrame AguaLFrontStringStateFrame AguaLFrontStringExprObserved
 AguaLFrontUniverseListStoreFrame AguaLStrLs1Pool AguaLStrLs1Execution
 AguaLInternLsPreservation AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix
 AguaLArenaNamePoolBounded AguaLArenaLiteralPoolBounded AguaLArenaNameLevelState
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListPoolBounded AguaLArenaExprObservation
 AguaLFrontStringWriteFrame AguaLFrontStringStateFrame AguaLFrontStringExprObserved
 AguaLFrontUniverseListStoreFrame AguaLStrLs1Pool AguaLStrLs1Execution.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLStrLs1Preservation.
Local Opaque U W add.

Theorem loaded names levels expressions lists fuel s value values final:
 PoolOK(heap s)->NamePoolBounded(heap s)->LiteralPoolBounded(heap s)->UniverseListPoolBounded(heap s)->
 NameLevelState names levels(heap s)->ExprObserved expressions(heap s)->
 UniverseListColumns(heap s)(universeListsOpen lists)(persistentUniverseLists lists)(scratchUniverseLists lists)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_ls1"[value]s=Ok(values,final)->
 PoolOK(heap final) /\NameLevelState names levels(heap final) /\ExprObserved expressions(heap final) /\
 PoolPrefixAgree(heap s)(heap final)(poolTop(heap s)) /\
 poolRead(heap final)(poolTop(heap s))=value /\poolTop(heap final)=add(poolTop(heap s))(W 1) /\
 words(heap final)(tier0 136)=words(heap s)(tier0 136) /\
 exists lists' handle,values=[handle] /\UniverseListsObserved lists'(heap final) /\
 UniverseListColumns(heap final)(universeListsOpen lists')(persistentUniverseLists lists')(scratchUniverseLists lists') /\
 UniverseListViewsExtend lists lists'.
Proof.
 intros Pool NameBounds LiteralBounds ListBounds Names Exprs Store Run.
 destruct(AguaLStrLs1Execution.loaded fuel s value values final Pool Run)
 as(k & returned & called & Fuel & Call & Values & Heap & AppendedPool & Prefix & Word & Top).
 pose proof(AguaLStrLs1Pool.frame(heap s)value)as Frame.
 pose proof(string_shared_state_frame names levels(heap s)(pushed(heap s)value)Frame Prefix NameBounds Names)as AppendedNames.
 pose proof(string_expr_observed expressions(heap s)(pushed(heap s)value)Frame Prefix LiteralBounds Exprs)as AppendedExprs.
 pose proof(universe_list_columns_pool_frame(heap s)(pushed(heap s)value)
  (universeListsOpen lists)(persistentUniverseLists lists)(scratchUniverseLists lists)Frame Prefix ListBounds Store)as AppendedStore.
 destruct(AguaLInternLsPreservation.loaded names levels expressions lists k
  (ready(State(heap s)(localsInit[value])))(poolTop(heap s))(W 1)returned called
  AppendedPool AppendedNames AppendedExprs AppendedStore Call)
 as(AfterPool & AfterNames & AfterExprs & AfterTop & AfterReads & AfterErec & Locals & lists' & handle & Returned & Observed & AfterStore & Extend).
 cbn[ready heap localsInit]in AfterTop,AfterReads,AfterErec.
 rewrite Heap;split;[exact AfterPool|split;[exact AfterNames|split;[exact AfterExprs|]]].
 split.
 - intros address Before;rewrite AfterReads;exact(Prefix address Before).
 - split;[rewrite AfterReads;exact Word|split;[rewrite AfterTop;exact Top|split]].
   + rewrite AfterErec;apply(string_frame_arrays _ _ Frame);discriminate.
   + exists lists',handle;split;[rewrite Values,Returned;reflexivity|].
     split;[exact Observed|split;[exact AfterStore|exact Extend]].
Qed.
End AguaLStrLs1Preservation.
Print Assumptions AguaLStrLs1Preservation.loaded.
