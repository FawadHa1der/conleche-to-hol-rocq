(* The actual root normalization starts with the empty cache and returns
   finite support for every normalized constructor in the same row order. *)
open Con_leche;;
open Source_container_prior_constructor_rows;;
open Source_root_key_rows;;
open Source_nest_key_invariant;;
let SOURCE_CONTAINER_PRIOR_ROOT_FINITE_ROWS = prove
 (`!S cval env phi r ctx blocks prior holes css outs st rel.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_whnfFrames r env /\
   GradedEnvModel S env cval /\ source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_lfpStoredRecords S env cval blocks /\ source_lfpPriorContainerCover prior env blocks /\
   source_lookupGrowth prior env /\ source_storedResolved prior env /\ source_resolutionCalls prior env r /\
   source_lfpShapeCoverage blocks /\ source_lfpCtorSyntaxCoverage env blocks /\
   source_lfpCtorReturnGuardCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\
   source_lfpFieldBoundCoverage S blocks /\
   LENGTH(source_ctxNames ctx)=LENGTH holes /\
   source_hiAt ctx 0=LENGTH(APPEND(source_ctxParams ctx)holes) /\
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   (!cs c. MEM cs css /\ MEM c cs ==> source_fvarRange(cv_type(FST c))=0 /\ source_bvarBound(cv_type(FST c))=0) /\
   (!cs c crest. MEM cs css /\ MEM c cs /\
    source_nestCrest(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)holes
     (source_instantiateLevels(cv_lparams(FST c))(MAP LParam(source_ctxLps ctx))(cv_type(FST c)))=SOME crest ==>
    source_constsResolve prior crest) /\
   (!rho rho'. rel rho rho' ==>
    GSat S cval env(source_variableContext(APPEND(source_ctxParams ctx)holes))phi rho /\
    GSat S cval env(source_variableContext(APPEND(source_ctxParams ctx)holes))phi rho') /\
   source_nestedRelationFrame S ctx(Level_eval phi(source_ctxSort ctx))[](source_hiAt ctx 0)rel /\
   source_nestRoot r env ctx holes css source_emptyNestState=INR(outs,st) ==>
   source_keysAll(source_nestedKeyUsable S cval env phi ctx)st /\
   ALL2(ALL2(source_finiteFieldRow S cval env phi r ctx source_whnfWalkFuel [](source_hiAt ctx 0)rel))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`css:((constant_val#num)list)list`;`source_nestedKeyUsable S cval env phi ctx`;
   `source_finiteFieldRow S cval env phi r ctx source_whnfWalkFuel [](source_hiAt ctx 0)rel`;
   `r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`holes:kexpr list`;`source_emptyNestState`;
   `outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`]SOURCE_NEST_ROOT_KEY_ROWS) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[SOURCE_KEYS_ALL_EMPTY] THEN
  MAP_EVERY X_GEN_TAC[`cs:(constant_val#num)list`;`before:source_nest_state`;
   `os:(source_nest_kind list#kexpr)list`;`after:source_nest_state`] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_CONTAINER_PRIOR_CTORS_FINITE_ROWS THEN MAP_EVERY EXISTS_TAC
   [`blocks:source_lfp_datum list`;`prior:kenv`;`MAP LParam(source_ctxLps ctx)`;
    `source_ctxParams ctx`;`source_ctxNames ctx`;`holes:kexpr list`;`before:source_nest_state`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_container_prior_root_rows_theorems=["SOURCE_CONTAINER_PRIOR_ROOT_FINITE_ROWS",SOURCE_CONTAINER_PRIOR_ROOT_FINITE_ROWS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PRIOR ROOT ROWS VERIFIED] %s\n%!" name)source_container_prior_root_rows_theorems;;
