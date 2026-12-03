(** Actual complete L calls determine the exact concrete checked-interner
    output, including its full physical cons stores. The input store
    relation is structural; neither a post graph nor readback is supplied.
    Returned words are proved canonical using the real probe bound.
    The generic program lookups are discharged by the loaded module. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaNullaryInternModel
 AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
 AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaNameStoreObservation AguaLArenaNameStoresProtected
 AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaLevelStoresProtected
 AguaLArenaProtectedObservations AguaLArenaProtectedNameStores AguaLArenaProtectedLevelStores
 AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation
 AguaLArenaUniverseListTables AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedLevelOperations AguaLArenaTypedNameProjection AguaLArenaTypedLevelProjection
 AguaLArenaTypedNameIntern AguaLArenaTypedLevelIntern AguaLArenaTypedInternProjectionNullary
 AguaLTypedNullaryInternExecution.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaNullaryInternModel
 AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
 AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaNameStoreObservation AguaLArenaNameStoresProtected
 AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaLevelStoresProtected
 AguaLArenaProtectedObservations AguaLArenaProtectedNameStores AguaLArenaProtectedLevelStores
 AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation
 AguaLArenaUniverseListTables AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedLevelOperations AguaLArenaTypedNameProjection AguaLArenaTypedLevelProjection
 AguaLArenaTypedNameIntern AguaLArenaTypedLevelIntern AguaLArenaTypedInternProjectionNullary
 AguaLTypedNullaryInternExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTypedNullaryInternStores.

Theorem n_anon_join_stores hashes st m mf : NameStores(nStoreGraph st)m ->
 ConstructorFrame CAnon m mf ->
 NullaryStore unit word NameKind(constructorSchema CAnon)mf(nScratchOn st)
  (anonRows(persistentNames(nStoreGraph(fst(nStoreIntern hashes st NAnonymous)))))
  (anonRows(scratchNames(nStoreGraph(fst(nStoreIntern hashes st NAnonymous))))) ->
 NameStores(nStoreGraph(fst(nStoreIntern hashes st NAnonymous)))mf.
Proof.
 intros[_[Anon[Str Num]]]Frame Own.
 destruct(n_anon_other_fields hashes st)as[Mode[SP[NP[SS NS]]]].
 apply name_stores_join.
 - cbn[nStoreGraph nameScratchOpen];rewrite Mode;exact Own.
 - cbn[nStoreGraph nameScratchOpen persistentNames scratchNames nTablesWords strRows];
   rewrite Mode,SP,SS.
   exact(protected_name_string CAnon m mf _ _ _ ltac:(discriminate)Frame Str).
 - cbn[nStoreGraph nameScratchOpen persistentNames scratchNames nTablesWords numRows];
   rewrite Mode,NP,NS.
   exact(protected_name_number CAnon m mf _ _ _ ltac:(discriminate)Frame Num).
Qed.
Theorem l_zero_join_stores hashes st m mf : LevelStores(lStoreGraph st)m ->
 ConstructorFrame CZero m mf ->
 NullaryStore unit word LevelKind(constructorSchema CZero)mf(lScratchOn st)
  (zeroRows(persistentLevels(lStoreGraph(fst(lStoreIntern hashes st LZeroView)))))
  (zeroRows(scratchLevels(lStoreGraph(fst(lStoreIntern hashes st LZeroView))))) ->
 LevelStores(lStoreGraph(fst(lStoreIntern hashes st LZeroView)))mf.
Proof.
 intros[Zero[Succ[Max[IMax Param]]]]Frame Own.
 destruct(l_zero_other_fields hashes st)as[Names[Mode[SP[MP[IP[PP[SS[MS[IS PS]]]]]]]]].
 unfold LevelStores;cbn[lStoreGraph levelScratchOpen persistentLevels scratchLevels lTablesWords
  zeroRows succRows maxRows imaxRows paramRows].
 rewrite Mode,SP,MP,IP,PP,SS,MS,IS,PS;split;[exact Own|].
 split.
 - exact(protected_word_column word LevelKind CZero CSucc 55(W 0)(fun x=>x)fnvWord m mf _ _ _
   ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Frame Succ).
 - split.
   + exact(protected_packed_column word LevelKind CZero CMax 56(W 0)(fun x=>x)fnvPair m mf _ _ _
     ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Frame Max).
   + split.
     * exact(protected_packed_column word LevelKind CZero CIMax 57(W 0)(fun x=>x)fnvPair m mf _ _ _
       ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Frame IMax).
     * exact(protected_word_store word LevelKind CZero CParam fnvWord m mf _ _ _
       ltac:(discriminate)Frame Param).
Qed.

Theorem n_anon_actual_store hashes st p fuel name findName pushName growth s values final :
 NameStores(nStoreGraph st)(heap s) ->
 lookup p findName=Some(exactNullaryFind 34) ->
 lookup p pushName=Some(exactNullaryPush 33 34(W 34)growth) ->
 lookup p name=Some(exactNullaryIntern findName pushName) ->
 invoke p(exec p fuel)name[]s=Ok(values,final) ->
 locals final=locals s /\
 values=[encode(snd(nStoreIntern hashes st NAnonymous))] /\
 nStoreInternChecked hashes st NAnonymous=
  Some(snd(nStoreIntern hashes st NAnonymous),fst(nStoreIntern hashes st NAnonymous)) /\
 NameStores(nStoreGraph(fst(nStoreIntern hashes st NAnonymous)))(heap final) /\
 ConstructorFrame CAnon(heap s)(heap final).
Proof.
 intros Stores Find Push Lookup Run;pose proof(proj1(proj2 Stores))as Own.
 destruct(typed_nullary_invoke unit word NameKind(constructorSchema CAnon)tt p fuel name findName pushName growth
  s(nScratchOn st)(anonRows(persistentNames(nStoreGraph st)))(anonRows(scratchNames(nStoreGraph st)))values final
  (nStoreDerOfView hashes st NAnonymous)(fun x=>match x with tt=>eq_refl end)
  (constructor_schema_wf CAnon)ltac:(split;reflexivity)eq_refl Own Find Push Lookup Run)
  as[Locals[value[Values[Fit Outcome]]]].
 pose proof(nullary_intern_model unit word NameKind(constructorSchema CAnon)tt
  (nStoreDerOfView hashes st NAnonymous)(heap s)(nScratchOn st)
  (anonRows(persistentNames(nStoreGraph st)))(anonRows(scratchNames(nStoreGraph st)))value(heap final)
  ltac:(split;reflexivity)Own Outcome)as Model.
 rewrite(n_anon_model hashes st(heap s)Stores)in Model;cbn beta iota zeta in Model.
 destruct Model as[Handle After].
 assert(Value:value=encode(snd(nStoreIntern hashes st NAnonymous))).
 { rewrite <-Handle;apply eq_sym;apply encode_decode;exact Fit. }
 pose proof(typed_nullary_call_frame unit word NameKind CAnon tt p fuel name findName pushName growth s
  (nScratchOn st)(anonRows(persistentNames(nStoreGraph st)))(anonRows(scratchNames(nStoreGraph st)))values final
  (fun x=>match x with tt=>eq_refl end)eq_refl Own Find Push Lookup Run)as Frame.
 split;[exact Locals|split;[now rewrite <-Value|split]].
 - apply n_checked_of_capacity;exact(n_anon_capacity st(heap s)Stores).
 - split;[exact(n_anon_join_stores hashes st(heap s)(heap final)Stores Frame After)|exact Frame].
Qed.

Theorem l_zero_actual_store hashes st p fuel name findName pushName growth s values final :
 LevelStores(lStoreGraph st)(heap s) ->
 lookup p findName=Some(exactNullaryFind 9) ->
 lookup p pushName=Some(exactNullaryPush 8 9(W 8)growth) ->
 lookup p name=Some(exactNullaryIntern findName pushName) ->
 invoke p(exec p fuel)name[]s=Ok(values,final) ->
 locals final=locals s /\
 values=[encode(snd(lStoreIntern hashes st LZeroView))] /\
 lStoreInternChecked hashes st LZeroView=
  Some(snd(lStoreIntern hashes st LZeroView),fst(lStoreIntern hashes st LZeroView)) /\
 LevelStores(lStoreGraph(fst(lStoreIntern hashes st LZeroView)))(heap final) /\
 ConstructorFrame CZero(heap s)(heap final).
Proof.
 intros Stores Find Push Lookup Run;pose proof(proj1 Stores)as Own.
 destruct(typed_nullary_invoke unit word LevelKind(constructorSchema CZero)tt p fuel name findName pushName growth
  s(lScratchOn st)(zeroRows(persistentLevels(lStoreGraph st)))(zeroRows(scratchLevels(lStoreGraph st)))values final
  (hpWord(lStoreDerOfView hashes st LZeroView))(fun x=>match x with tt=>eq_refl end)
  (constructor_schema_wf CZero)ltac:(split;reflexivity)eq_refl Own Find Push Lookup Run)
  as[Locals[value[Values[Fit Outcome]]]].
 pose proof(nullary_intern_model unit word LevelKind(constructorSchema CZero)tt
  (hpWord(lStoreDerOfView hashes st LZeroView))(heap s)(lScratchOn st)
  (zeroRows(persistentLevels(lStoreGraph st)))(zeroRows(scratchLevels(lStoreGraph st)))value(heap final)
  ltac:(split;reflexivity)Own Outcome)as Model.
 rewrite(l_zero_model hashes st(heap s)Stores)in Model;cbn beta iota zeta in Model.
 destruct Model as[Handle After].
 assert(Value:value=encode(snd(lStoreIntern hashes st LZeroView))).
 { rewrite <-Handle;apply eq_sym;apply encode_decode;exact Fit. }
 pose proof(typed_nullary_call_frame unit word LevelKind CZero tt p fuel name findName pushName growth s
  (lScratchOn st)(zeroRows(persistentLevels(lStoreGraph st)))(zeroRows(scratchLevels(lStoreGraph st)))values final
  (fun x=>match x with tt=>eq_refl end)eq_refl Own Find Push Lookup Run)as Frame.
 split;[exact Locals|split;[now rewrite <-Value|split]].
 - apply l_checked_of_capacity;exact(l_zero_capacity st(heap s)Stores).
 - split;[exact(l_zero_join_stores hashes st(heap s)(heap final)Stores Frame After)|exact Frame].
Qed.

End AguaLTypedNullaryInternStores.
Print Assumptions AguaLTypedNullaryInternStores.n_anon_actual_store.
Print Assumptions AguaLTypedNullaryInternStores.l_zero_actual_store.
