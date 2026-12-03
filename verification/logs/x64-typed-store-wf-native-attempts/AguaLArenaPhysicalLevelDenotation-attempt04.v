(** Complete heap-based level/list interpretation. Every recursive level
    node comes from physicalLevelView, every parameter name from the actual
    name heap, and every list handle from the physical list pool. No graph
    or externally supplied name decoder is an argument to these readers.

    The graphs appear only in the proofs relating these heap reads to the
    source stores. Equalities cover failure as well as success. Canonical
    fuels are the exact nested source counts, not shortened successful fuel.
    This closes the graph-only level traversal boundary for denotation;
    reachable-state representation and native execution remain separate. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaLArenaHandle
 AguaLArenaNameMemorySyntax AguaLArenaNameStores AguaLArenaLevelSyntax
 AguaLArenaLevelStores AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes
 AguaLArenaUniverseListPhysical AguaLArenaUniverseListSyntax
 AguaLArenaUniverseListColumnStore AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameProjection AguaLArenaTypedLevelProjection
 AguaLArenaTypedLevelDenotation AguaLArenaTypedStoreProjection
 AguaLArenaTypedLsStore AguaLArenaTypedLsDenotation.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaNameMemorySyntax
 AguaLArenaNameStores AguaLArenaLevelSyntax AguaLArenaLevelStores
 AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLArenaUniverseListPhysical
 AguaLArenaUniverseListSyntax AguaLArenaUniverseListColumnStore
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection
 AguaLArenaTypedLevelProjection AguaLArenaTypedLevelDenotation
 AguaLArenaTypedStoreProjection AguaLArenaTypedLsStore AguaLArenaTypedLsDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPhysicalLevelDenotation.

Fixpoint denotePhysicalLevel m nameFuel levelFuel h : option Syntax.Level :=
 match levelFuel with
 | O=>None
 | Datatypes.S rest=>match physicalLevelView m h with
   | None=>None
   | Some NodeZero=>Some Syntax.LZero
   | Some(NodeSucc u)=>option_map Syntax.LSucc(denotePhysicalLevel m nameFuel rest u)
   | Some(NodeMax u v)=>match denotePhysicalLevel m nameFuel rest u,
       denotePhysicalLevel m nameFuel rest v with
     | Some a,Some b=>Some(Syntax.LMax a b) | _,_=>None end
   | Some(NodeIMax u v)=>match denotePhysicalLevel m nameFuel rest u,
       denotePhysicalLevel m nameFuel rest v with
     | Some a,Some b=>Some(Syntax.LIMax a b) | _,_=>None end
   | Some(NodeParam n)=>option_map Syntax.LParam(denoteMemorySyntaxName m nameFuel n)
   end
 end.

Definition denotePhysicalUniverseList m nameFuel levelFuel h : option(list Syntax.Level) :=
 match physicalUniverseListView m h with
 | None=>None
 | Some handles=>readUniverseHandles(denotePhysicalLevel m nameFuel levelFuel)handles
 end.

Theorem physical_level_syntax_readback graph m nameFuel : LevelStores graph m -> forall fuel h,
 denotePhysicalLevel m nameFuel fuel h=
 denoteSyntaxLevel(denoteMemorySyntaxName m nameFuel)graph fuel h.
Proof.
 Local Opaque U W.
 intros Stores fuel;induction fuel as[|fuel IH];intro h;[reflexivity|].
 cbn[denotePhysicalLevel];rewrite syntax_level_step,(physical_level_view_stores graph m h Stores).
 destruct(option_map fst(levelView graph h))as[node|];[destruct node|];
  try reflexivity;rewrite !IH;reflexivity.
Qed.

Theorem physical_level_canonical st m h :
 NStoreNumbersFit(lNames st) -> NameStores(nStoreGraph(lNames st))m ->
 LevelStores(lStoreGraph st)m ->
 denotePhysicalLevel m(canonicalNameFuel st)(canonicalLevelFuel st)(encode h)=lDenote st h.
Proof.
 intros Numbers Names Levels.
 rewrite(physical_level_syntax_readback(lStoreGraph st)m(canonicalNameFuel st)Levels).
 exact(l_store_denote_memory st m h Numbers Names).
Qed.

Theorem physical_level_canonical_word st m w :
 NStoreNumbersFit(lNames st) -> NameStores(nStoreGraph(lNames st))m ->
 LevelStores(lStoreGraph st)m -> U w<hmodulus ->
 denotePhysicalLevel m(canonicalNameFuel st)(canonicalLevelFuel st)w=
 lDenote st(@decode LevelKind w).
Proof.
 intros Numbers Names Levels Fit;rewrite <-(encode_decode LevelKind w Fit)at 1.
 apply physical_level_canonical;assumption.
Qed.

Theorem physical_level_list_readback graph m nameFuel levelFuel :
 LevelStores graph m -> forall handles,
 readUniverseHandles(denotePhysicalLevel m nameFuel levelFuel)handles=
 readUniverseHandles(denoteSyntaxLevel(denoteMemorySyntaxName m nameFuel)graph levelFuel)handles.
Proof.
 intros Stores handles;induction handles as[|h rest IH];[reflexivity|].
 cbn[readUniverseHandles];rewrite(physical_level_syntax_readback graph m nameFuel Stores),IH;reflexivity.
Qed.

Theorem physical_universe_list_readback graph m nameFuel levelFuel h : LevelStores graph m ->
 denotePhysicalUniverseList m nameFuel levelFuel h=
 denoteMemoryUniverseList graph m nameFuel levelFuel h.
Proof.
 intro Levels;unfold denotePhysicalUniverseList,denoteMemoryUniverseList.
 destruct(physicalUniverseListView m h)as[handles|];[|reflexivity].
 apply physical_level_list_readback;exact Levels.
Qed.

Theorem physical_universe_list_canonical st m h :
 NStoreNumbersFit(lNames(lsLevels st)) -> NameStores(nStoreGraph(lNames(lsLevels st)))m ->
 LevelStores(lStoreGraph(lsLevels st))m ->
 UniverseListColumns m(lsScratchOn st)(ConLeche.AguaLArenaUniverseListTables.AguaLArenaUniverseListTables.lsTableWords(lsPers st))(ConLeche.AguaLArenaUniverseListTables.AguaLArenaUniverseListTables.lsTableWords(lsScr st)) ->
 denotePhysicalUniverseList m(canonicalNameFuel(lsLevels st))(canonicalLevelFuel(lsLevels st))(encode h)=
 lsDenote st h.
Proof.
 intros Numbers Names Levels Columns.
 rewrite(physical_universe_list_readback(lStoreGraph(lsLevels st))m
  (canonicalNameFuel(lsLevels st))(canonicalLevelFuel(lsLevels st))(encode h)Levels).
 apply ls_denote_columns_memory;assumption.
Qed.

Theorem physical_universe_list_canonical_word st m w :
 NStoreNumbersFit(lNames(lsLevels st)) -> NameStores(nStoreGraph(lNames(lsLevels st)))m ->
 LevelStores(lStoreGraph(lsLevels st))m ->
 UniverseListColumns m(lsScratchOn st)(ConLeche.AguaLArenaUniverseListTables.AguaLArenaUniverseListTables.lsTableWords(lsPers st))(ConLeche.AguaLArenaUniverseListTables.AguaLArenaUniverseListTables.lsTableWords(lsScr st)) -> U w<hmodulus ->
 denotePhysicalUniverseList m(canonicalNameFuel(lsLevels st))(canonicalLevelFuel(lsLevels st))w=
 lsDenote st(@decode LevelsKind w).
Proof.
 intros Numbers Names Levels Columns Fit;rewrite <-(encode_decode LevelsKind w Fit)at 1.
 apply physical_universe_list_canonical;assumption.
Qed.

End AguaLArenaPhysicalLevelDenotation.
Print Assumptions AguaLArenaPhysicalLevelDenotation.physical_level_syntax_readback.
Print Assumptions AguaLArenaPhysicalLevelDenotation.physical_level_canonical_word.
Print Assumptions AguaLArenaPhysicalLevelDenotation.physical_universe_list_canonical_word.
