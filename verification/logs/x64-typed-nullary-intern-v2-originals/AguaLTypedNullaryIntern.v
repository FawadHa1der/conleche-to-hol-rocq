(** Complete node-operation endpoints for anonymous names and zero levels.
    Each result records the exact computed typed store, the actual checked
    interner equation, full source WF, canonical denotation, physical store
    preservation and the original source write frame. These records package
    conclusions; none is an input invariant or an interpretation oracle.

    No input name/level readback is needed for these nullary constructors.
    In particular arbitrary numeric names elsewhere are not silently made
    representable. String validity, abstract hash realization, RSlice and
    full enclosing Ls/E/Core invariants remain separate obligations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchemas
 AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
 AguaLArenaNameGraph AguaLArenaNameDenotation AguaLArenaNameSyntax AguaLArenaNameMemorySyntax
 AguaLArenaNameStores AguaLArenaNameStoresProtected AguaLArenaLevelGraph AguaLArenaLevelDenotation
 AguaLArenaLevelSyntax AguaLArenaLevelStores AguaLArenaLevelStoresProtected
 AguaLArenaProtectedObservations AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaLevelPhysicalMetadata
 AguaLArenaUniverseListTables AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations AguaLArenaTypedLevelOperations
 AguaLArenaTypedNameProjection AguaLArenaTypedLevelProjection AguaLArenaTypedNameDenotation AguaLArenaTypedLevelDenotation
 AguaLArenaTypedNameRank AguaLArenaTypedLevelRank AguaLArenaTypedNameWF AguaLArenaTypedLevelWF
 AguaLArenaTypedNameInternAppend AguaLArenaTypedLevelInternAppend AguaLArenaTypedNameIntern AguaLArenaTypedLevelIntern
 AguaLArenaTypedLevelWFProjection AguaLArenaTypedStoreProjection AguaLArenaTypedState
 AguaLArenaTypedNameInternState AguaLArenaTypedLevelInternState AguaLTypedNullaryInternStores.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchemas
 AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
 AguaLArenaNameGraph AguaLArenaNameDenotation AguaLArenaNameSyntax AguaLArenaNameMemorySyntax
 AguaLArenaNameStores AguaLArenaNameStoresProtected AguaLArenaLevelGraph AguaLArenaLevelDenotation
 AguaLArenaLevelSyntax AguaLArenaLevelStores AguaLArenaLevelStoresProtected
 AguaLArenaProtectedObservations AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaLevelPhysicalMetadata
 AguaLArenaUniverseListTables AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations AguaLArenaTypedLevelOperations
 AguaLArenaTypedNameProjection AguaLArenaTypedLevelProjection AguaLArenaTypedNameDenotation AguaLArenaTypedLevelDenotation
 AguaLArenaTypedNameRank AguaLArenaTypedLevelRank AguaLArenaTypedNameWF AguaLArenaTypedLevelWF
 AguaLArenaTypedNameInternAppend AguaLArenaTypedLevelInternAppend AguaLArenaTypedNameIntern AguaLArenaTypedLevelIntern
 AguaLArenaTypedLevelWFProjection AguaLArenaTypedStoreProjection AguaLArenaTypedState
 AguaLArenaTypedNameInternState AguaLArenaTypedLevelInternState AguaLTypedNullaryInternStores.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTypedNullaryIntern.

Definition nanonAfter hashes st := fst(nStoreIntern hashes st NAnonymous).
Definition nanonHandle hashes st := snd(nStoreIntern hashes st NAnonymous).
Definition zeroAfterTyped hashes st := fst(lStoreIntern hashes st LZeroView).
Definition zeroHandleTyped hashes st := snd(lStoreIntern hashes st LZeroView).

Record NAnonExecution hashes st rank s values final : Prop := {
 nanon_locals:locals final=locals s;
 nanon_values:values=[encode(nanonHandle hashes st)];
 nanon_checked:nStoreInternChecked hashes st NAnonymous=Some(nanonHandle hashes st,nanonAfter hashes st);
 nanon_wf:NWFAt hashes(nanonAfter hashes st)(nInternRank st rank NAnonymous);
 nanon_view:nStoreView(nanonAfter hashes st)(nanonHandle hashes st)=Some NAnonymous;
 nanon_derived:nStoreDerived(nanonAfter hashes st)(nanonHandle hashes st)=W 1723;
 nanon_denotation:nDenote(nanonAfter hashes st)(nanonHandle hashes st)=Some Syntax.NAnon;
 nanon_memory:denoteMemorySyntaxName(heap final)(Datatypes.S(nNodeCount(nanonAfter hashes st)))
   (encode(nanonHandle hashes st))=Some Syntax.NAnon;
 nanon_stores:NameStores(nStoreGraph(nanonAfter hashes st))(heap final);
 nanon_old_views:forall h v,nStoreView st h=Some v -> nStoreView(nanonAfter hashes st)h=Some v;
 nanon_old_denotation:forall h,NLive st h -> nDenote(nanonAfter hashes st)h=nDenote st h;
 nanon_mode:nScratchOn(nanonAfter hashes st)=nScratchOn st;
 nanon_frame:ConstructorFrame CAnon(heap s)(heap final);
 nanon_level_frame:forall graph,LevelStores graph(heap s) -> LevelStores graph(heap final)
}.

Theorem nanon_actual hashes st rank p fuel name findName pushName growth s values final :
 NWFAt hashes st rank -> NameStores(nStoreGraph st)(heap s) ->
 lookup p findName=Some(exactNullaryFind 34) ->
 lookup p pushName=Some(exactNullaryPush 33 34(W 34)growth) ->
 lookup p name=Some(exactNullaryIntern findName pushName) ->
 invoke p(exec p fuel)name[]s=Ok(values,final) -> NAnonExecution hashes st rank s values final.
Proof.
 intros WF Stores Find Push Lookup Run.
 destruct(n_anon_actual_store hashes st p fuel name findName pushName growth s values final
  Stores Find Push Lookup Run)as[Locals[Values[Checked[After Frame]]]].
 assert(Valid:NViewOK st NAnonymous)by(intros c Bad;contradiction).
 destruct(n_checked_spec hashes st rank NAnonymous(nanonHandle hashes st)(nanonAfter hashes st)WF Valid Checked)
  as[Full[View[Der[Denote[Total[Views[Old Mode]]]]]]].
 assert(Memory:denoteMemorySyntaxName(heap final)(Datatypes.S(nNodeCount(nanonAfter hashes st)))
  (encode(nanonHandle hashes st))=Some Syntax.NAnon).
 { rewrite(name_memory_syntax_readback(nStoreGraph(nanonAfter hashes st))(heap final)
    (Datatypes.S(nNodeCount(nanonAfter hashes st)))(encode(nanonHandle hashes st))After).
   unfold denoteSyntaxName;cbn[denoteName].
   rewrite n_store_encoded_view,View;reflexivity. }
 constructor;try assumption.
 - intros graph Levels;exact(level_stores_protected graph CAnon(heap s)(heap final)
    ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Frame Levels).
Qed.

Record ZeroExecution hashes st rank s values final : Prop := {
 zero_locals:locals final=locals s;
 zero_values:values=[encode(zeroHandleTyped hashes st)];
 zero_checked:lStoreInternChecked hashes st LZeroView=Some(zeroHandleTyped hashes st,zeroAfterTyped hashes st);
 zero_wf:LWFAt hashes(zeroAfterTyped hashes st)(lInternRank st rank LZeroView);
 zero_view:lStoreView(zeroAfterTyped hashes st)(zeroHandleTyped hashes st)=Some LZeroView;
 zero_derived:lStoreDerived(zeroAfterTyped hashes st)(zeroHandleTyped hashes st)=LevelDerived(W 1)false;
 zero_denotation:lDenote(zeroAfterTyped hashes st)(zeroHandleTyped hashes st)=Some Syntax.LZero;
 zero_memory:canonicalMemoryLevelReader(zeroAfterTyped hashes st)(heap final)
   (encode(zeroHandleTyped hashes st))=Some Syntax.LZero;
 zero_parameter_bit:levelHasParam arenaTagTable(heap final)(encode(zeroHandleTyped hashes st))=W 0;
 zero_stores:LevelStores(lStoreGraph(zeroAfterTyped hashes st))(heap final);
 zero_names:lNames(zeroAfterTyped hashes st)=lNames st;
 zero_old_views:forall h v,lStoreView st h=Some v -> lStoreView(zeroAfterTyped hashes st)h=Some v;
 zero_old_denotation:forall h,LLive st h -> lDenote(zeroAfterTyped hashes st)h=lDenote st h;
 zero_mode:lScratchOn(zeroAfterTyped hashes st)=lScratchOn st;
 zero_frame:ConstructorFrame CZero(heap s)(heap final);
 zero_name_frame:forall graph,NameStores graph(heap s) -> NameStores graph(heap final)
}.

Theorem zero_actual hashes st rank p fuel name findName pushName growth s values final :
 LWFAt hashes st rank -> LevelStores(lStoreGraph st)(heap s) ->
 lookup p findName=Some(exactNullaryFind 9) ->
 lookup p pushName=Some(exactNullaryPush 8 9(W 8)growth) ->
 lookup p name=Some(exactNullaryIntern findName pushName) ->
 invoke p(exec p fuel)name[]s=Ok(values,final) -> ZeroExecution hashes st rank s values final.
Proof.
 intros WF Stores Find Push Lookup Run.
 destruct(l_zero_actual_store hashes st p fuel name findName pushName growth s values final
  Stores Find Push Lookup Run)as[Locals[Values[Checked[After Frame]]]].
 assert(Valid:LViewOK st LZeroView)by(constructor;intros c Bad;contradiction).
 destruct(l_checked_spec hashes st rank LZeroView(zeroHandleTyped hashes st)(zeroAfterTyped hashes st)WF Valid Checked)
  as[Full[View[Der[Denote[Total[Views[Old[Names Mode]]]]]]]].
 pose proof(l_wf_encoded_view hashes(zeroAfterTyped hashes st)(lInternRank st rank LZeroView)
  (zeroHandleTyped hashes st)LZeroView Full View)as PhysicalView.
 assert(Memory:canonicalMemoryLevelReader(zeroAfterTyped hashes st)(heap final)
  (encode(zeroHandleTyped hashes st))=Some Syntax.LZero).
 { unfold canonicalMemoryLevelReader,canonicalLevelFuel,denoteSyntaxLevel;cbn[denoteLevel].
   rewrite PhysicalView;reflexivity. }
 assert(Bit:levelHasParam arenaTagTable(heap final)(encode(zeroHandleTyped hashes st))=W 0).
 { rewrite(level_view_metadata(lStoreGraph(zeroAfterTyped hashes st))(heap final)
    (encode(zeroHandleTyped hashes st))(lNodeWords LZeroView)
    (hpWord(lStoreDerived(zeroAfterTyped hashes st)(zeroHandleTyped hashes st)))
    (level_stores_observed _ _ After)PhysicalView),Der;reflexivity. }
 constructor;try assumption.
 - intros graph NamesBefore;exact(name_stores_protected CZero graph(heap s)(heap final)
    ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Frame NamesBefore).
Qed.

(** The AM result is the actual nested AState operation. Field-frame
    theorems intern_n_node_fields/intern_l_node_fields apply to these exact
    equations; full enclosing state invariants are not inferred. *)
Theorem nanon_actual_am hashes a rank p fuel name findName pushName growth s values final :
 NWFAt hashes(eNames(arenaStore a))rank -> NameStores(nStoreGraph(eNames(arenaStore a)))(heap s) ->
 lookup p findName=Some(exactNullaryFind 34) ->
 lookup p pushName=Some(exactNullaryPush 33 34(W 34)growth) ->
 lookup p name=Some(exactNullaryIntern findName pushName) ->
 invoke p(exec p fuel)name[]s=Ok(values,final) ->
 internNNode hashes NAnonymous a=ArenaOK(nanonHandle hashes(eNames(arenaStore a)),
  withArenaNames a(nanonAfter hashes(eNames(arenaStore a)))) /\
 NAnonExecution hashes(eNames(arenaStore a))rank s values final.
Proof.
 intros WF Stores Find Push Lookup Run.
 pose proof(nanon_actual hashes(eNames(arenaStore a))rank p fuel name findName pushName growth
  s values final WF Stores Find Push Lookup Run)as Result.
 split;[rewrite intern_n_node_checked,(nanon_checked _ _ _ _ _ _ Result);reflexivity|exact Result].
Qed.
Theorem zero_actual_am hashes a rank p fuel name findName pushName growth s values final :
 LWFAt hashes(eLevels(arenaStore a))rank -> LevelStores(lStoreGraph(eLevels(arenaStore a)))(heap s) ->
 lookup p findName=Some(exactNullaryFind 9) ->
 lookup p pushName=Some(exactNullaryPush 8 9(W 8)growth) ->
 lookup p name=Some(exactNullaryIntern findName pushName) ->
 invoke p(exec p fuel)name[]s=Ok(values,final) ->
 internLNode hashes LZeroView a=ArenaOK(zeroHandleTyped hashes(eLevels(arenaStore a)),
  withArenaLevels a(zeroAfterTyped hashes(eLevels(arenaStore a)))) /\
 ZeroExecution hashes(eLevels(arenaStore a))rank s values final.
Proof.
 intros WF Stores Find Push Lookup Run.
 pose proof(zero_actual hashes(eLevels(arenaStore a))rank p fuel name findName pushName growth
  s values final WF Stores Find Push Lookup Run)as Result.
 split;[rewrite intern_l_node_checked,(zero_checked _ _ _ _ _ _ Result);reflexivity|exact Result].
Qed.

End AguaLTypedNullaryIntern.
Print Assumptions AguaLTypedNullaryIntern.nanon_actual.
Print Assumptions AguaLTypedNullaryIntern.zero_actual.
Print Assumptions AguaLTypedNullaryIntern.nanon_actual_am.
Print Assumptions AguaLTypedNullaryIntern.zero_actual_am.
