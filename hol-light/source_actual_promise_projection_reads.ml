(* Ordered literal-support and projection queries through actual promise
   forces. Boolean conjunctions are executed with the source's short
   circuit behavior. A trusted projection bypasses the certificate read;
   a failed structural guard does not force a constructor certificate. *)
open Con_leche;;
open Source_inference;;
open Source_refinement_inference;;
open Source_literals;;
open Source_literal_ops;;
open Source_indexed_literal_guards;;
open Source_cached_calls;;
open Source_cached_projection_reduction;;
open Source_actual_promise_protocol;;
open Source_actual_promise_force;;
open Source_actual_promise_index_reads;;
open Source_actual_promise_state_composition;;
open Source_actual_promise_core_spine;;
let SOURCE_PROMISE_GUARD_LIST = new_recursive_definition list_RECURSION
 `(!fe size sync actor.source_promiseGuardList [] fe size sync actor=
    source_promiseLift(source_cachedPure T)) /\
  (!guard rest fe size sync actor.source_promiseGuardList(CONS guard rest)fe size sync actor=
    source_promiseBind(source_promiseFindCached fe size sync actor(FST guard))
     (\info.if source_optGuard(SND guard)info then source_promiseGuardList rest fe size sync actor
       else source_promiseLift(source_cachedPure F)))`;;
let SOURCE_PROMISE_GUARD_LIST_REFINES = prove
 (`!guards fe size sync actor.source_promiseRefines size sync
   (source_promiseGuardList guards fe size sync actor)
   (\slots.source_cachedPure(ALL(\guard.source_optGuard(SND guard)
     (source_indexedFind(source_promiseIndex fe slots)(FST guard)))guards))`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_PROMISE_GUARD_LIST;ALL;SOURCE_PROMISE_LIFT_REFINES];
    REWRITE_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_GUARD_LIST;SOURCE_PROMISE_BIND;
     SOURCE_PROMISE_FIND_CACHED;SOURCE_PROMISE_LIFT;SOURCE_CACHED_PURE;
     distinctness "sum";injectivity "sum";PAIR_EQ;ALL] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
    ASM_MESON_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_INDEX_FIND_FINAL;
      SOURCE_PROMISE_INDEX_FIND_PROGRESS;SOURCE_FORCE_RUN;SOURCE_FORCE_RUN_APPEND;SOURCE_FORCE_RUN_GOOD]]);;
let SOURCE_PROMISE_NAT_GUARDS = new_definition
 `source_promiseNatGuards=[(natName,source_natIndInfo);(natZeroName,source_natZeroInfo);
   (natSuccName,source_natSuccInfo)]`;;
let SOURCE_PROMISE_STRING_GUARDS = new_definition
 `source_promiseStringGuards=APPEND source_promiseNatGuards
   [(source_stringName,source_monoConstType(ESort(LSucc LZero)));
    (stringOfListName,source_monoConstType source_stringOfListType);
    (listName,source_oneLevelType source_listType);
    (listNilName,source_oneLevelType source_listNilType);
    (listConsName,source_oneLevelType source_listConsType);
    (charName,source_monoConstType(ESort(LSucc LZero)));
    (charOfNatName,source_monoConstType source_charOfNatType)]`;;
let SOURCE_PROMISE_NAT_SUPPORTED_REFINES = prove
 (`!fe size sync actor.source_promiseRefines size sync
   (source_promiseGuardList source_promiseNatGuards fe size sync actor)
   (\slots.source_cachedPure(source_indexedNatSupported(source_promiseIndex fe slots)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`source_promiseNatGuards`;`fe:source_indexed_env`;`size:num`;`sync:num->bool`;`actor:num`]
    SOURCE_PROMISE_GUARD_LIST_REFINES) THEN
  REWRITE_TAC[SOURCE_PROMISE_NAT_GUARDS;SOURCE_INDEXED_NAT_SUPPORTED;ALL;FST;SND]);;
let SOURCE_PROMISE_STRING_SUPPORTED_REFINES = prove
 (`!fe size sync actor.source_promiseRefines size sync
   (source_promiseGuardList source_promiseStringGuards fe size sync actor)
   (\slots.source_cachedPure(source_indexedStrSupported(source_promiseIndex fe slots)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`source_promiseStringGuards`;`fe:source_indexed_env`;`size:num`;`sync:num->bool`;`actor:num`]
    SOURCE_PROMISE_GUARD_LIST_REFINES) THEN
  REWRITE_TAC[SOURCE_PROMISE_STRING_GUARDS;SOURCE_PROMISE_NAT_GUARDS;
    SOURCE_INDEXED_STR_SUPPORTED;SOURCE_INDEXED_NAT_SUPPORTED;ALL;APPEND;FST;SND]);;
let SOURCE_PROMISE_LIT_MAJOR = new_definition
 `source_promiseLitMajor fe size sync actor wh d e=match e with
   ELit(LitStr s) -> source_promiseBind
     (source_promiseGuardList source_promiseStringGuards fe size sync actor)
     (\good.if good then wh d(strLitToConstructor s) else source_promiseLift(source_cachedPure e))
  | ELit(LitNat n) -> source_promiseBind
     (source_promiseGuardList source_promiseNatGuards fe size sync actor)
     (\good.source_promiseLift(source_cachedPure(if good then natLitToConstructor n else e)))
  | _ -> source_promiseLift(source_cachedPure e)`;;
let SOURCE_PROMISE_PROJ_LIT = new_definition
 `source_promiseProjLit fe size sync actor wh d e=match e with
   ELit(LitStr s) -> source_promiseBind
     (source_promiseGuardList source_promiseStringGuards fe size sync actor)
     (\good.if good then wh d(strLitToConstructor s) else source_promiseLift(source_cachedPure e))
  | _ -> source_promiseLift(source_cachedPure e)`;;
let SOURCE_PROMISE_LIT_MAJOR_REFINES = prove
 (`!fe size sync actor wh r.
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) ==>
   !d e.source_promiseRefines size sync(source_promiseLitMajor fe size sync actor wh d e)
    (\slots.source_cachedLitMajor(r slots)(source_promiseIndex fe slots)d e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PROMISE_LIT_MAJOR;SOURCE_CACHED_LIT_MAJOR] THEN
  TRY(REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES]) THEN
  REPEAT(source_refinement_match_case_tac THEN REWRITE_TAC[]) THEN
  REWRITE_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_BIND;SOURCE_PROMISE_LIFT;SOURCE_CACHED_PURE;
    distinctness "sum";injectivity "sum";PAIR_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_MESON_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_NAT_SUPPORTED_REFINES;
    SOURCE_PROMISE_STRING_SUPPORTED_REFINES;SOURCE_FORCE_RUN;SOURCE_FORCE_RUN_APPEND;SOURCE_FORCE_RUN_GOOD]);;
let SOURCE_PROMISE_PROJ_LIT_REFINES = prove
 (`!fe size sync actor wh r.
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) ==>
   !d e.source_promiseRefines size sync(source_promiseProjLit fe size sync actor wh d e)
    (\slots.source_cachedProjLit(r slots)(source_promiseIndex fe slots)d e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PROMISE_PROJ_LIT;SOURCE_CACHED_PROJ_LIT] THEN
  TRY(REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES]) THEN
  REPEAT(source_refinement_match_case_tac THEN REWRITE_TAC[]) THEN
  REWRITE_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_BIND;SOURCE_PROMISE_LIFT;SOURCE_CACHED_PURE;
    distinctness "sum";injectivity "sum";PAIR_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_MESON_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_STRING_SUPPORTED_REFINES;
    SOURCE_FORCE_RUN;SOURCE_FORCE_RUN_APPEND;SOURCE_FORCE_RUN_GOOD]);;
let SOURCE_PROMISE_PROJ_CACHED = new_definition
 `source_promiseProjCached fe size sync actor name index st before commands result after <=>
   ?answer.source_promiseIndexProjRun fe size sync actor name index before commands answer after /\
    result=INR(answer,st)`;;
let SOURCE_PROMISE_PROJ_CACHED_REFINES = prove
 (`!fe size sync actor name index.source_promiseRefines size sync
   (source_promiseProjCached fe size sync actor name index)
   (\slots.source_cachedPure(source_indexedFindProj(source_promiseIndex fe slots)name index))`,
  REWRITE_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_PROJ_CACHED;SOURCE_CACHED_PURE] THEN
  MESON_TAC[SOURCE_PROMISE_INDEX_PROJ_FINAL;SOURCE_PROMISE_INDEX_PROJ_RUN;
    SOURCE_PROMISE_INDEX_TABLE_PROGRESS]);;
let SOURCE_PROMISE_PROJ_CERT = new_definition
 `source_promiseProjCert fe size sync actor verified c args=
   if verified then source_promiseBind(source_promiseFindCached fe size sync actor c)
    (\info.source_promiseLift(source_cachedPure(match info with
      SOME(CICtor cv np nf) -> ~(source_peelPis(LENGTH args)(cv_type cv)=NONE) | _ -> F)))
   else source_promiseLift(source_cachedPure T)`;;
let SOURCE_PROMISE_PROJ_CERT_REFINES = prove
 (`!fe size sync actor verified c args.source_promiseRefines size sync
   (source_promiseProjCert fe size sync actor verified c args)
   (\slots.source_cachedPure(source_indexedProjCertAt(source_promiseIndex fe slots)verified c args))`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `verified:bool` THEN
  REWRITE_TAC[SOURCE_PROMISE_PROJ_CERT;SOURCE_INDEXED_PROJ_CERT_AT;SOURCE_INDEXED_PROJ_CERT] THEN
  TRY(REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES]) THEN
  REWRITE_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_BIND;SOURCE_PROMISE_FIND_CACHED;
    SOURCE_PROMISE_LIFT;SOURCE_CACHED_PURE;distinctness "sum";injectivity "sum";PAIR_EQ] THEN
  MESON_TAC[SOURCE_PROMISE_INDEX_FIND_PROGRESS;SOURCE_PROMISE_INDEX_FIND_FINAL;
    SOURCE_FORCE_RUN;SOURCE_FORCE_RUN_APPEND;SOURCE_FORCE_RUN_GOOD]);;
let SOURCE_PROMISE_PROJECTION_SELECT = new_definition
 `source_promiseProjectionSelect mode fe size sync actor sn i c=
   source_promiseBind(source_promiseProjCached fe size sync actor sn i)
    (\found.match found with NONE -> source_promiseLift(source_cachedPure NONE)
     | SOME entry -> match getAppFn c with EConst k us ->
       let args=getAppArgs c in
       if k=source_pe_ctor entry /\ i<source_pe_numfields entry /\
        LENGTH args=source_pe_numparams entry+source_pe_numfields entry /\
        LENGTH us=LENGTH(source_pe_levelparams entry) /\ source_entryFireOk entry us then
        source_promiseBind(source_promiseProjCert fe size sync actor(source_verifiedChecks mode)k args)
         (\ok.source_promiseLift(source_cachedPure
           (if ok then SOME(source_nth(source_pe_numparams entry+i)args) else NONE)))
       else source_promiseLift(source_cachedPure NONE)
      | _ -> source_promiseLift(source_cachedPure NONE))`;;
let SOURCE_PROMISE_PROJECTION_SELECT_REFINES = prove
 (`!mode fe size sync actor sn i c.source_promiseRefines size sync
   (source_promiseProjectionSelect mode fe size sync actor sn i c)
   (\slots.source_cachedPure(source_indexedProjectionSelect mode(source_promiseIndex fe slots)sn i c))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_PROJECTION_SELECT;
    SOURCE_PROMISE_BIND;SOURCE_PROMISE_LIFT;SOURCE_CACHED_PURE;
    distinctness "sum";injectivity "sum";PAIR_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_MESON_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_PROJ_CACHED_REFINES;
    SOURCE_PROMISE_PROJ_CERT_REFINES;SOURCE_INDEXED_PROJECTION_SELECT;
    SOURCE_FORCE_RUN;SOURCE_FORCE_RUN_APPEND;SOURCE_FORCE_RUN_GOOD;LET_DEF;LET_END_DEF]);;
let SOURCE_PROMISE_REDUCE_PROJECTION = new_definition
 `source_promiseReduceProjection mode fe size sync actor wh d sn i c=
   source_promiseBind(source_promiseProjLit fe size sync actor wh d c)
    (source_promiseProjectionSelect mode fe size sync actor sn i)`;;
let SOURCE_PROMISE_REDUCE_PROJECTION_REFINES = prove
 (`!mode fe size sync actor wh r.
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) ==>
   !d sn i c.source_promiseRefines size sync
    (source_promiseReduceProjection mode fe size sync actor wh d sn i c)
    (\slots.source_cachedReduceProjection mode(r slots)(source_promiseIndex fe slots)d sn i c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_REDUCE_PROJECTION;SOURCE_CACHED_REDUCE_PROJECTION] THEN
  MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN
  ASM_MESON_TAC[SOURCE_PROMISE_PROJ_LIT_REFINES;SOURCE_PROMISE_PROJECTION_SELECT_REFINES]);;
let source_actual_promise_projection_reads_theorems=[
 "SOURCE_PROMISE_GUARD_LIST_REFINES",SOURCE_PROMISE_GUARD_LIST_REFINES;
 "SOURCE_PROMISE_NAT_SUPPORTED_REFINES",SOURCE_PROMISE_NAT_SUPPORTED_REFINES;
 "SOURCE_PROMISE_STRING_SUPPORTED_REFINES",SOURCE_PROMISE_STRING_SUPPORTED_REFINES;
 "SOURCE_PROMISE_LIT_MAJOR_REFINES",SOURCE_PROMISE_LIT_MAJOR_REFINES;
 "SOURCE_PROMISE_PROJ_LIT_REFINES",SOURCE_PROMISE_PROJ_LIT_REFINES;
 "SOURCE_PROMISE_PROJ_CACHED_REFINES",SOURCE_PROMISE_PROJ_CACHED_REFINES;
 "SOURCE_PROMISE_PROJ_CERT_REFINES",SOURCE_PROMISE_PROJ_CERT_REFINES;
 "SOURCE_PROMISE_PROJECTION_SELECT_REFINES",SOURCE_PROMISE_PROJECTION_SELECT_REFINES;
 "SOURCE_PROMISE_REDUCE_PROJECTION_REFINES",SOURCE_PROMISE_REDUCE_PROJECTION_REFINES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL PROMISE PROJECTION READS VERIFIED] %s\n%!" name)source_actual_promise_projection_reads_theorems;;
