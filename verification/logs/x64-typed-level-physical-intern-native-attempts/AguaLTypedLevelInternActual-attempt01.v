(** Actual parameter/successor/max/imax invokes refine the exact concrete
    checked source interner and preserve all five physical level stores.
    Both lookup-hit bounds and miss capacity come from the real execution.
    No post graph, decoder correctness, allocation success or FNV/mixHash
    identification is assumed. Failed source calls are not made total. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaFindRenaming AguaLArenaGrowHash
 AguaLArenaWordAppend AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternModel
 AguaLArenaLevelColumnPushInvoke AguaLArenaLevelInternModel AguaLArenaPairColumnPushInvoke
 AguaLArenaPairLevelInternCode AguaLArenaPairLevelInternModel AguaLArenaHandleTagTable
 AguaLArenaNameStores AguaLArenaLevelStores AguaLArenaLevelGraph AguaLArenaProtectedObservations
 AguaLArenaParamCallProtected AguaLArenaSuccCallNames AguaLArenaBinaryCallNames AguaLArenaBinaryLevelObservation
 AguaLArenaUniverseListTables AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations AguaLArenaTypedLevelOperations
 AguaLArenaTypedLevelProjection AguaLArenaTypedLevelWF AguaLArenaTypedLevelInternAppend AguaLArenaTypedLevelIntern
 AguaLArenaTypedInternProjectionNullary AguaLTypedLevelInternMetadata AguaLTypedLevelInternCapacity
 AguaLTypedLevelInternModel AguaLTypedLevelInternExecution AguaLTypedLevelInternFrame AguaLTypedLevelInternStores.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaFindRenaming AguaLArenaGrowHash
 AguaLArenaWordAppend AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternModel
 AguaLArenaLevelColumnPushInvoke AguaLArenaLevelInternModel AguaLArenaPairColumnPushInvoke
 AguaLArenaPairLevelInternCode AguaLArenaPairLevelInternModel AguaLArenaHandleTagTable
 AguaLArenaNameStores AguaLArenaLevelStores AguaLArenaLevelGraph AguaLArenaProtectedObservations
 AguaLArenaParamCallProtected AguaLArenaSuccCallNames AguaLArenaBinaryCallNames AguaLArenaBinaryLevelObservation
 AguaLArenaUniverseListTables AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations AguaLArenaTypedLevelOperations
 AguaLArenaTypedLevelProjection AguaLArenaTypedLevelWF AguaLArenaTypedLevelInternAppend AguaLArenaTypedLevelIntern
 AguaLArenaTypedInternProjectionNullary AguaLTypedLevelInternMetadata AguaLTypedLevelInternCapacity
 AguaLTypedLevelInternModel AguaLTypedLevelInternExecution AguaLTypedLevelInternFrame AguaLTypedLevelInternStores.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTypedLevelInternActual.

Definition TypedInternFrame v m mf := match v with
 |LZeroView=>ConstructorFrame CZero m mf
 |LSuccView _=>ColumnConstructorFrame CSucc 55 m mf
 |LMaxView _ _=>ColumnConstructorFrame CMax 56 m mf
 |LIMaxView _ _=>ColumnConstructorFrame CIMax 57 m mf
 |LParamView _=>ConstructorFrame CParam m mf end.
Record TypedLevelInternPhysical hashes st v s values final : Prop := {
 typed_intern_locals:locals final=locals s;
 typed_intern_values:values=[encode(snd(lStoreIntern hashes st v))];
 typed_intern_checked:lStoreInternChecked hashes st v=
   Some(snd(lStoreIntern hashes st v),fst(lStoreIntern hashes st v));
 typed_intern_stores:LevelStores(lStoreGraph(fst(lStoreIntern hashes st v)))(heap final);
 typed_intern_frame:TypedInternFrame v(heap s)(heap final);
 typed_intern_names:forall names,NameStores names(heap s)->NameStores names(heap final)
}.

Theorem param_actual_stores hashes st rank n p fuel name findName pushName pb sb s values final :
 LWFAt hashes st rank -> LViewOK st(LParamView n) -> LevelStores(lStoreGraph st)(heap s) ->
 WordBases(constructorSchema CParam)pb sb ->
 lookup p findName=Some(exactKeyedFind(slotArray(constructorSchema CParam))1) -> lookup p pushName=Some(completeWordPush(constructorSchema CParam)) ->
 lookup p name=Some(exactWordIntern findName pushName pb sb) ->
 invoke p(exec p fuel)name[encode n]s=Ok(values,final) ->
 TypedLevelInternPhysical hashes st(LParamView n)s values final.
Proof.
 intros WF Valid Stores Bases Find Push Lookup Run.
 pose proof(typed_own_before st(heap s)(LParamView n)Stores)as Before.
 cbn[TypedLevelOwn lStoreGraph persistentLevels scratchLevels]in Before.
 destruct(typed_word_intern_invoke word LevelKind(constructorSchema CParam) p fuel name findName pushName pb sb s(encode n)values final(lScratchOn st)_ _(hpWord(lStoreDerOfView hashes st(LParamView n)))
  Bases(constructor_schema_wf CParam)eq_refl Before Find Push Lookup Run)as[value[Values[Locals[Fit Outcome]]]].
 pose proof(param_outcome_typed_capacity st n pb sb (hpWord(lStoreDerOfView hashes st(LParamView n)))(heap s)value(heap final)Outcome)as Cap.
 pose proof(word_intern_model word LevelKind(constructorSchema CParam) pb sb(encode n)(hpWord(lStoreDerOfView hashes st(LParamView n)))(heap s)(lScratchOn st)_ _ value(heap final)Bases Before Outcome)as Model.
 rewrite(param_intern_model_projection hashes st n Cap)in Model.
 destruct Model as[Decoded OwnAfter].
 assert(Encoded:value=encode(snd(lStoreIntern hashes st(LParamView n)))).
 { rewrite <-Decoded;symmetry;apply encode_decode;exact Fit. }
 assert(Own:TypedLevelOwn(LParamView n)(fst(lStoreIntern hashes st(LParamView n)))(heap final)).
 { cbn[TypedLevelOwn];rewrite l_intern_flag;exact OwnAfter. }
 pose proof(proj2(param_call_protected p fuel name findName pushName pb sb s(encode n)(lScratchOn st)_ _ values final Before Find Push Lookup Run))as Frame.
 constructor.
 - exact Locals.
 - rewrite <-Encoded;exact Values.
 - exact(l_checked_of_capacity hashes st(LParamView n)Cap).
 - exact(param_join_typed_stores hashes st n(heap s)(heap final)Stores Frame Own).
 - exact Frame.
 - intros names Names;exact(proj1(param_call_names names p fuel name findName pushName pb sb s(encode n)(lScratchOn st)_ _ values final Names Before Find Push Lookup Run)).
Qed.

Theorem succ_actual_stores hashes st rank u p fuel name findName pushName pb sb s values final :
 LWFAt hashes st rank -> LViewOK st(LSuccView u) -> LevelStores(lStoreGraph st)(heap s) ->
 WordBases(constructorSchema CSucc)pb sb ->
 lookup p findName=Some(exactKeyedFind(slotArray(constructorSchema CSucc))1) -> lookup p pushName=Some(completeLevelColumnPush(constructorSchema CSucc)55 arenaTagTable) ->
 lookup p name=Some(exactWordIntern findName pushName pb sb) ->
 invoke p(exec p fuel)name[encode u]s=Ok(values,final) ->
 TypedLevelInternPhysical hashes st(LSuccView u)s values final.
Proof.
 intros WF Valid Stores Bases Find Push Lookup Run.
 pose proof(typed_own_before st(heap s)(LSuccView u)Stores)as Before.
 cbn[TypedLevelOwn lStoreGraph persistentLevels scratchLevels]in Before.
 destruct(typed_level_intern_invoke LevelKind(constructorSchema CSucc)55 arenaTagTable p fuel name findName pushName pb sb s(encode u)values final(lScratchOn st)_ _(hpWord(lStoreDerOfView hashes st(LSuccView u)))
  Bases(constructor_schema_wf CSucc)eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Before (typed_succ_heap_metadata hashes st rank(heap s)u WF Stores Valid)Find Push Lookup Run)as[value[Values[Locals[Fit Outcome]]]].
 pose proof(succ_outcome_typed_capacity st u pb sb (hpWord(lStoreDerOfView hashes st(LSuccView u)))(heap s)value(heap final)Outcome)as Cap.
 pose proof(level_intern_model LevelKind(constructorSchema CSucc)55 pb sb(encode u)(hpWord(lStoreDerOfView hashes st(LSuccView u)))(heap s)(lScratchOn st)_ _ value(heap final)Bases Before Outcome)as Model.
 rewrite(succ_intern_model_projection hashes st u Cap)in Model.
 destruct Model as[Decoded OwnAfter].
 assert(Encoded:value=encode(snd(lStoreIntern hashes st(LSuccView u)))).
 { rewrite <-Decoded;symmetry;apply encode_decode;exact Fit. }
 assert(Own:TypedLevelOwn(LSuccView u)(fst(lStoreIntern hashes st(LSuccView u)))(heap final)).
 { cbn[TypedLevelOwn];rewrite l_intern_flag;exact OwnAfter. }
 pose proof(proj2(typed_succ_invoke_frame arenaTagTable p fuel name findName pushName pb sb s(encode u)(lScratchOn st)_ _ values final(proj1 Before)Find Push Lookup Run))as Frame.
 constructor.
 - exact Locals.
 - rewrite <-Encoded;exact Values.
 - exact(l_checked_of_capacity hashes st(LSuccView u)Cap).
 - exact(succ_join_typed_stores hashes st u(heap s)(heap final)Stores Frame Own).
 - exact Frame.
 - intros names Names;exact(proj1(proj2(succ_call_names_preserved names arenaTagTable p fuel name findName pushName pb sb s(encode u)(lScratchOn st)_ _ values final Names(proj1 Before)Find Push Lookup Run))).
Qed.

Theorem max_actual_stores hashes st rank u v p fuel name findName pushName pb sb s values final :
 LWFAt hashes st rank -> LViewOK st(LMaxView u v) -> LevelStores(lStoreGraph st)(heap s) ->
 WordBases(constructorSchema CMax)pb sb ->
 lookup p findName=Some(exactKeyedFind(slotArray(constructorSchema CMax))2) -> lookup p pushName=Some(completePairColumnPush(constructorSchema CMax)56 arenaTagTable) ->
 lookup p name=Some(exactPairLevelIntern findName pushName pb sb) ->
 invoke p(exec p fuel)name[encode u;encode v]s=Ok(values,final) ->
 TypedLevelInternPhysical hashes st(LMaxView u v)s values final.
Proof.
 intros WF Valid Stores Bases Find Push Lookup Run.
 pose proof(typed_own_before st(heap s)(LMaxView u v)Stores)as Before.
 cbn[TypedLevelOwn lStoreGraph persistentLevels scratchLevels]in Before.
 destruct(typed_pair_level_intern_invoke LevelKind(constructorSchema CMax)56 arenaTagTable p fuel name findName pushName pb sb s(encode u)(encode v)values final(lScratchOn st)_ _(hpWord(lStoreDerOfView hashes st(LMaxView u v)))
  Bases(constructor_schema_wf CMax)eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Before (typed_max_heap_metadata hashes st rank(heap s)u v WF Stores Valid)Find Push Lookup Run)as[A[B[value[Values[Locals[Fit Outcome]]]]]].
 pose proof(max_outcome_typed_capacity st u v pb sb (hpWord(lStoreDerOfView hashes st(LMaxView u v)))(heap s)value(heap final)Outcome)as Cap.
 pose proof(pair_level_intern_model LevelKind(constructorSchema CMax)56 pb sb(encode u,encode v)(hpWord(lStoreDerOfView hashes st(LMaxView u v)))(heap s)(lScratchOn st)_ _ value(heap final)Bases Before Outcome)as Model.
 rewrite(max_intern_model_projection hashes st u v Cap)in Model.
 destruct Model as[Decoded OwnAfter].
 assert(Encoded:value=encode(snd(lStoreIntern hashes st(LMaxView u v)))).
 { rewrite <-Decoded;symmetry;apply encode_decode;exact Fit. }
 assert(Own:TypedLevelOwn(LMaxView u v)(fst(lStoreIntern hashes st(LMaxView u v)))(heap final)).
 { cbn[TypedLevelOwn];rewrite l_intern_flag;exact OwnAfter. }
 pose proof(proj2(typed_binary_invoke_frame false arenaTagTable p fuel name findName pushName pb sb s(encode u)(encode v)(lScratchOn st)_ _ values final Before Find Push Lookup Run))as Frame.
 constructor.
 - exact Locals.
 - rewrite <-Encoded;exact Values.
 - exact(l_checked_of_capacity hashes st(LMaxView u v)Cap).
 - exact(max_join_typed_stores hashes st u v(heap s)(heap final)Stores Frame Own).
 - exact Frame.
 - intros names Names;exact(proj1(proj2(binary_call_names_preserved names false arenaTagTable p fuel name findName pushName pb sb s(encode u)(encode v)(lScratchOn st)_ _ values final Names Before Find Push Lookup Run))).
Qed.

Theorem imax_actual_stores hashes st rank u v p fuel name findName pushName pb sb s values final :
 LWFAt hashes st rank -> LViewOK st(LIMaxView u v) -> LevelStores(lStoreGraph st)(heap s) ->
 WordBases(constructorSchema CIMax)pb sb ->
 lookup p findName=Some(exactKeyedFind(slotArray(constructorSchema CIMax))2) -> lookup p pushName=Some(completePairColumnPush(constructorSchema CIMax)57 arenaTagTable) ->
 lookup p name=Some(exactPairLevelIntern findName pushName pb sb) ->
 invoke p(exec p fuel)name[encode u;encode v]s=Ok(values,final) ->
 TypedLevelInternPhysical hashes st(LIMaxView u v)s values final.
Proof.
 intros WF Valid Stores Bases Find Push Lookup Run.
 pose proof(typed_own_before st(heap s)(LIMaxView u v)Stores)as Before.
 cbn[TypedLevelOwn lStoreGraph persistentLevels scratchLevels]in Before.
 destruct(typed_pair_level_intern_invoke LevelKind(constructorSchema CIMax)57 arenaTagTable p fuel name findName pushName pb sb s(encode u)(encode v)values final(lScratchOn st)_ _(hpWord(lStoreDerOfView hashes st(LIMaxView u v)))
  Bases(constructor_schema_wf CIMax)eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Before (typed_imax_heap_metadata hashes st rank(heap s)u v WF Stores Valid)Find Push Lookup Run)as[A[B[value[Values[Locals[Fit Outcome]]]]]].
 pose proof(imax_outcome_typed_capacity st u v pb sb (hpWord(lStoreDerOfView hashes st(LIMaxView u v)))(heap s)value(heap final)Outcome)as Cap.
 pose proof(pair_level_intern_model LevelKind(constructorSchema CIMax)57 pb sb(encode u,encode v)(hpWord(lStoreDerOfView hashes st(LIMaxView u v)))(heap s)(lScratchOn st)_ _ value(heap final)Bases Before Outcome)as Model.
 rewrite(imax_intern_model_projection hashes st u v Cap)in Model.
 destruct Model as[Decoded OwnAfter].
 assert(Encoded:value=encode(snd(lStoreIntern hashes st(LIMaxView u v)))).
 { rewrite <-Decoded;symmetry;apply encode_decode;exact Fit. }
 assert(Own:TypedLevelOwn(LIMaxView u v)(fst(lStoreIntern hashes st(LIMaxView u v)))(heap final)).
 { cbn[TypedLevelOwn];rewrite l_intern_flag;exact OwnAfter. }
 pose proof(proj2(typed_binary_invoke_frame true arenaTagTable p fuel name findName pushName pb sb s(encode u)(encode v)(lScratchOn st)_ _ values final Before Find Push Lookup Run))as Frame.
 constructor.
 - exact Locals.
 - rewrite <-Encoded;exact Values.
 - exact(l_checked_of_capacity hashes st(LIMaxView u v)Cap).
 - exact(imax_join_typed_stores hashes st u v(heap s)(heap final)Stores Frame Own).
 - exact Frame.
 - intros names Names;exact(proj1(proj2(binary_call_names_preserved names true arenaTagTable p fuel name findName pushName pb sb s(encode u)(encode v)(lScratchOn st)_ _ values final Names Before Find Push Lookup Run))).
Qed.

End AguaLTypedLevelInternActual.
Print Assumptions AguaLTypedLevelInternActual.param_actual_stores.
Print Assumptions AguaLTypedLevelInternActual.succ_actual_stores.
Print Assumptions AguaLTypedLevelInternActual.max_actual_stores.
Print Assumptions AguaLTypedLevelInternActual.imax_actual_stores.
