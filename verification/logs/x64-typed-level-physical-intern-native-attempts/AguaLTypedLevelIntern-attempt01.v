(** Concrete canonical endpoints for the four non-nullary level calls.
    The result below packages conclusions, never an input correctness
    invariant. The actual call establishes checked success, exact return
    encoding and every physical table; full source LWFAt supplies recursive
    canonical meaning at the exact nested NStore/LStore count+1 fuels.

    Numeric representability is explicit for all stored name number nodes.
    Unbounded Nat remains in the typed source. UTF-8 convention/source
    String validity, source hash realization, RSlice, whole Ls/E/Core
    reachability, execution totality and native x64 remain separate. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaFindRenaming AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternModel
 AguaLArenaLevelColumnPushInvoke AguaLArenaPairColumnPushInvoke AguaLArenaPairLevelInternCode AguaLArenaHandleTagTable
 AguaLArenaUniverseListTables AguaLArenaLevelColumnCode AguaLArenaNameStores AguaLArenaLevelStores AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes
 AguaLArenaPhysicalLevelDenotation AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedNameProjection AguaLArenaTypedLevelProjection AguaLArenaTypedLevelDenotation
 AguaLArenaTypedLevelRank AguaLArenaTypedLevelOperations AguaLArenaTypedLevelWF AguaLArenaTypedLevelWFProjection
 AguaLArenaTypedStoreProjection AguaLArenaTypedLevelInternAppend AguaLArenaTypedLevelIntern
 AguaLArenaTypedState AguaLArenaTypedLevelInternState AguaLTypedLevelInternMetadata AguaLTypedLevelInternActual.
Import ListNotations Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaFindRenaming AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternModel
 AguaLArenaLevelColumnPushInvoke AguaLArenaPairColumnPushInvoke AguaLArenaPairLevelInternCode AguaLArenaHandleTagTable
 AguaLArenaUniverseListTables AguaLArenaLevelColumnCode AguaLArenaNameStores AguaLArenaLevelStores AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes
 AguaLArenaPhysicalLevelDenotation AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedNameProjection AguaLArenaTypedLevelProjection AguaLArenaTypedLevelDenotation
 AguaLArenaTypedLevelRank AguaLArenaTypedLevelOperations AguaLArenaTypedLevelWF AguaLArenaTypedLevelWFProjection
 AguaLArenaTypedStoreProjection AguaLArenaTypedLevelInternAppend AguaLArenaTypedLevelIntern
 AguaLArenaTypedState AguaLArenaTypedLevelInternState AguaLTypedLevelInternMetadata AguaLTypedLevelInternActual.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTypedLevelIntern.

Definition levelInternAfter hashes st v := fst(lStoreIntern hashes st v).
Definition levelInternHandle hashes st v := snd(lStoreIntern hashes st v).
Record ConcreteLevelIntern hashes st rank v s values final : Prop := {
 concrete_execution:TypedLevelInternPhysical hashes st v s values final;
 concrete_wf:LWFAt hashes(levelInternAfter hashes st v)(lInternRank st rank v);
 concrete_view:lStoreView(levelInternAfter hashes st v)(levelInternHandle hashes st v)=Some v;
 concrete_derived:lStoreDerived(levelInternAfter hashes st v)(levelInternHandle hashes st v)=lStoreDerOfView hashes st v;
 concrete_denotation:lDenote(levelInternAfter hashes st v)(levelInternHandle hashes st v)=lDenoteView st v;
 concrete_denotes:exists level,lDenoteView st v=Some level;
 concrete_heap_view:physicalLevelView(heap final)(encode(levelInternHandle hashes st v))=Some(lNodeWords v);
 concrete_heap_flag:levelHasParam arenaTagTable(heap final)(encode(levelInternHandle hashes st v))=hpWord(lStoreDerOfView hashes st v);
 concrete_heap_denotation:denotePhysicalLevel(heap final)
   (canonicalNameFuel(levelInternAfter hashes st v))(canonicalLevelFuel(levelInternAfter hashes st v))
   (encode(levelInternHandle hashes st v))=lDenoteView st v;
 concrete_input_readback:forall h,denotePhysicalLevel(heap s)(canonicalNameFuel st)(canonicalLevelFuel st)
   (encode h)=lDenote st h;
 concrete_output_readback:forall h,denotePhysicalLevel(heap final)
   (canonicalNameFuel(levelInternAfter hashes st v))(canonicalLevelFuel(levelInternAfter hashes st v))
   (encode h)=lDenote(levelInternAfter hashes st v)h;
 concrete_old_views:forall h w,lStoreView st h=Some w->lStoreView(levelInternAfter hashes st v)h=Some w;
 concrete_old_denotation:forall h,LLive st h->lDenote(levelInternAfter hashes st v)h=lDenote st h;
 concrete_names:lNames(levelInternAfter hashes st v)=lNames st;
 concrete_mode:lScratchOn(levelInternAfter hashes st v)=lScratchOn st
}.

Theorem actual_stores_canonical hashes st rank v s values final :
 LWFAt hashes st rank -> LViewOK st v -> NStoreNumbersFit(lNames st) ->
 NameStores(nStoreGraph(lNames st))(heap s) -> LevelStores(lStoreGraph st)(heap s) ->
 TypedLevelInternPhysical hashes st v s values final -> ConcreteLevelIntern hashes st rank v s values final.
Proof.
 intros WF Valid Numbers Names Stores Physical.
 pose proof(typed_intern_checked hashes st v s values final Physical)as Checked.
 pose proof(typed_intern_stores hashes st v s values final Physical)as AfterStores.
 destruct(l_checked_spec hashes st rank v(levelInternHandle hashes st v)(levelInternAfter hashes st v)
  WF Valid Checked)as[AfterWF[View[Der[Denote[Total[Views[Old[SameNames Mode]]]]]]]].
 assert(AfterNumbers:NStoreNumbersFit(lNames(levelInternAfter hashes st v))).
 { rewrite SameNames;exact Numbers. }
 assert(AfterNames:NameStores(nStoreGraph(lNames(levelInternAfter hashes st v)))(heap final)).
 { rewrite SameNames;exact(typed_intern_names hashes st v s values final Physical _ Names). }
 assert(ReadAfter:forall h,denotePhysicalLevel(heap final)
   (canonicalNameFuel(levelInternAfter hashes st v))(canonicalLevelFuel(levelInternAfter hashes st v))
   (encode h)=lDenote(levelInternAfter hashes st v)h).
 { intro h;exact(physical_level_canonical(levelInternAfter hashes st v)(heap final)h
    AfterNumbers AfterNames AfterStores). }
 assert(Flag:levelHasParam arenaTagTable(heap final)(encode(levelInternHandle hashes st v))=
   hpWord(lStoreDerOfView hashes st v)).
 { rewrite(typed_live_heap_flag hashes(levelInternAfter hashes st v)(lInternRank st rank v)
    (heap final)(levelInternHandle hashes st v)AfterWF AfterStores(ex_intro _ v View)),Der;reflexivity. }
 constructor;try assumption.
 - destruct Total as[level Read];exists level;rewrite <-Denote;exact Read.
 - rewrite(physical_level_view_stores(lStoreGraph(levelInternAfter hashes st v))(heap final)
    (encode(levelInternHandle hashes st v))AfterStores).
   rewrite(l_wf_encoded_view hashes(levelInternAfter hashes st v)(lInternRank st rank v)
    (levelInternHandle hashes st v)v AfterWF View);reflexivity.
 - rewrite ReadAfter;exact Denote.
 - intro h;exact(physical_level_canonical st(heap s)h Numbers Names Stores).
Qed.

(** Exact full AState update, preserving the actual Memos/Caches/Pins and
    enclosing E/Ls records as established by intern_l_node_fields. *)
Theorem concrete_intern_am hashes st rank v s values final a :
 ConcreteLevelIntern hashes st rank v s values final -> eLevels(arenaStore a)=st ->
 internLNode hashes v a=ArenaOK(levelInternHandle hashes st v,withArenaLevels a(levelInternAfter hashes st v)).
Proof.
 intros Result Store;rewrite intern_l_node_checked,Store.
 rewrite(typed_intern_checked hashes st v s values final
  (concrete_execution hashes st rank v s values final Result));reflexivity.
Qed.

Theorem concrete_old_heap_denotation hashes st rank v s values final h :
 ConcreteLevelIntern hashes st rank v s values final -> LLive st h ->
 denotePhysicalLevel(heap final)(canonicalNameFuel(levelInternAfter hashes st v))
  (canonicalLevelFuel(levelInternAfter hashes st v))(encode h)=
 denotePhysicalLevel(heap s)(canonicalNameFuel st)(canonicalLevelFuel st)(encode h).
Proof.
 intros Result Live.
 rewrite(concrete_output_readback hashes st rank v s values final Result h),
  (concrete_input_readback hashes st rank v s values final Result h).
 exact(concrete_old_denotation hashes st rank v s values final Result h Live).
Qed.

Theorem param_actual hashes st rank n p fuel name findName pushName pb sb s values final :
 LWFAt hashes st rank -> LViewOK st(LParamView n) -> NStoreNumbersFit(lNames st) ->
 NameStores(nStoreGraph(lNames st))(heap s) -> LevelStores(lStoreGraph st)(heap s) ->
 WordBases(constructorSchema CParam)pb sb ->
 lookup p findName=Some(exactKeyedFind(slotArray(constructorSchema CParam))1) -> lookup p pushName=Some(completeWordPush(constructorSchema CParam)) ->
 lookup p name=Some(exactWordIntern findName pushName pb sb) ->
 invoke p(exec p fuel)name[encode n]s=Ok(values,final) ->
 ConcreteLevelIntern hashes st rank(LParamView n)s values final.
Proof.
 intros WF Valid Numbers Names Stores Bases Find Push Lookup Run.
 apply actual_stores_canonical;[exact WF|exact Valid|exact Numbers|exact Names|exact Stores|].
 exact(param_actual_stores hashes st rank n p fuel name findName pushName pb sb s values final
  WF Valid Stores Bases Find Push Lookup Run).
Qed.

Theorem succ_actual hashes st rank u p fuel name findName pushName pb sb s values final :
 LWFAt hashes st rank -> LViewOK st(LSuccView u) -> NStoreNumbersFit(lNames st) ->
 NameStores(nStoreGraph(lNames st))(heap s) -> LevelStores(lStoreGraph st)(heap s) ->
 WordBases(constructorSchema CSucc)pb sb ->
 lookup p findName=Some(exactKeyedFind(slotArray(constructorSchema CSucc))1) -> lookup p pushName=Some(completeLevelColumnPush(constructorSchema CSucc)55 arenaTagTable) ->
 lookup p name=Some(exactWordIntern findName pushName pb sb) ->
 invoke p(exec p fuel)name[encode u]s=Ok(values,final) ->
 ConcreteLevelIntern hashes st rank(LSuccView u)s values final.
Proof.
 intros WF Valid Numbers Names Stores Bases Find Push Lookup Run.
 apply actual_stores_canonical;[exact WF|exact Valid|exact Numbers|exact Names|exact Stores|].
 exact(succ_actual_stores hashes st rank u p fuel name findName pushName pb sb s values final
  WF Valid Stores Bases Find Push Lookup Run).
Qed.

Theorem max_actual hashes st rank u v p fuel name findName pushName pb sb s values final :
 LWFAt hashes st rank -> LViewOK st(LMaxView u v) -> NStoreNumbersFit(lNames st) ->
 NameStores(nStoreGraph(lNames st))(heap s) -> LevelStores(lStoreGraph st)(heap s) ->
 WordBases(constructorSchema CMax)pb sb ->
 lookup p findName=Some(exactKeyedFind(slotArray(constructorSchema CMax))2) -> lookup p pushName=Some(completePairColumnPush(constructorSchema CMax)56 arenaTagTable) ->
 lookup p name=Some(exactPairLevelIntern findName pushName pb sb) ->
 invoke p(exec p fuel)name[encode u;encode v]s=Ok(values,final) ->
 ConcreteLevelIntern hashes st rank(LMaxView u v)s values final.
Proof.
 intros WF Valid Numbers Names Stores Bases Find Push Lookup Run.
 apply actual_stores_canonical;[exact WF|exact Valid|exact Numbers|exact Names|exact Stores|].
 exact(max_actual_stores hashes st rank u v p fuel name findName pushName pb sb s values final
  WF Valid Stores Bases Find Push Lookup Run).
Qed.

Theorem imax_actual hashes st rank u v p fuel name findName pushName pb sb s values final :
 LWFAt hashes st rank -> LViewOK st(LIMaxView u v) -> NStoreNumbersFit(lNames st) ->
 NameStores(nStoreGraph(lNames st))(heap s) -> LevelStores(lStoreGraph st)(heap s) ->
 WordBases(constructorSchema CIMax)pb sb ->
 lookup p findName=Some(exactKeyedFind(slotArray(constructorSchema CIMax))2) -> lookup p pushName=Some(completePairColumnPush(constructorSchema CIMax)57 arenaTagTable) ->
 lookup p name=Some(exactPairLevelIntern findName pushName pb sb) ->
 invoke p(exec p fuel)name[encode u;encode v]s=Ok(values,final) ->
 ConcreteLevelIntern hashes st rank(LIMaxView u v)s values final.
Proof.
 intros WF Valid Numbers Names Stores Bases Find Push Lookup Run.
 apply actual_stores_canonical;[exact WF|exact Valid|exact Numbers|exact Names|exact Stores|].
 exact(imax_actual_stores hashes st rank u v p fuel name findName pushName pb sb s values final
  WF Valid Stores Bases Find Push Lookup Run).
Qed.

End AguaLTypedLevelIntern.
Print Assumptions AguaLTypedLevelIntern.actual_stores_canonical.
Print Assumptions AguaLTypedLevelIntern.concrete_intern_am.
Print Assumptions AguaLTypedLevelIntern.param_actual.
Print Assumptions AguaLTypedLevelIntern.succ_actual.
Print Assumptions AguaLTypedLevelIntern.max_actual.
Print Assumptions AguaLTypedLevelIntern.imax_actual.
