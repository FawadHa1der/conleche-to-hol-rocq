(* The preceding accepted environment may contain earlier generated recursors.
   Its actual historical checker services are used throughout this proof. *)
(* Successful source checks supply the raw prior support and concrete
   binding geometry needed by the root finite-support construction. *)
open Con_leche;;
open Source_container_history_services;;
open Source_block_decl_scope;;
open Source_constants;;
open Source_full_table_names;;
open Source_container_history_resolution_fold_services;;
open Source_knot;;
open Source_nest_root;;
open Source_resolution_ctor_checks;;
open Source_resolution_formers;;
open Source_resolution_install;;
open Source_uniform_crest_support;;
open Source_container_history_state;;
open Source_container_history_state;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_recursive_support;;
open Source_accepted_root_records;;
open Source_accepted_positivity;;
let SOURCE_CONTAINER_HISTORY_ACCEPTED_ROOT_SUPPORT_GUARDS = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode.
   source_containerHistoryState S cval(source_flattenEnv base) /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestUniform ctx css=INR T ==>
   source_storedResolved(source_flattenEnv base)out /\
   source_resolutionCalls(source_flattenEnv base)out(source_core mode) /\
   source_whnfFrames(source_core mode)out /\
   LENGTH(source_ctxNames ctx)=LENGTH hs /\ source_hiAt ctx 0=LENGTH(APPEND(source_ctxParams ctx)hs) /\
   source_boundVariables(APPEND(source_ctxParams ctx)hs) /\
   (!cs c. MEM cs css /\ MEM c cs ==> source_fvarRange(cv_type(FST c))=0 /\ source_bvarBound(cv_type(FST c))=0) /\
   (!cs c crest. MEM cs css /\ MEM c cs /\
    source_nestCrest(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)hs
     (source_instantiateLevels(cv_lparams(FST c))(MAP LParam(source_ctxLps ctx))(cv_type(FST c)))=SOME crest ==>
    source_constsResolve(source_flattenEnv base)crest)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_storedResolved(source_flattenEnv base)(source_flattenEnv base) /\
    source_resolutionProjections(source_flattenEnv base)(source_flattenEnv base) /\
    source_resolutionInstalledHeads(source_flattenEnv base)(source_flattenEnv base)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_FOLD_RESOLUTION_METADATA];ALL_TAC] THEN
  SUBGOAL_THEN `source_projectionNames(source_flattenEnv base)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FULL_FOLD_PROJECTION_NAMES];ALL_TAC] THEN
  SUBGOAL_THEN `!cs:(constant_val#num)list. !c:constant_val#num. MEM cs css /\ MEM c cs ==>
    source_checkConstantVal(source_core mode)out(FST c)=INR T /\ source_nestUniformOk ctx(FST c)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_zip(source_bs_members p1)(cvs:constant_val list)`;`source_core mode`;`out:kenv`;`out:kenv`;
      `p1:source_block_shape`;`(css:((constant_val#num)list)list,sorts:((klevel list)list)list)`]SOURCE_BLOCK_CTORS_VALIDATED) THEN
    ASM_REWRITE_TAC[FST] THEN UNDISCH_TAC `source_nestUniform ctx css=INR T` THEN
    REWRITE_TAC[SOURCE_NEST_UNIFORM_RUN;GSYM ALL_MEM] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_STORED_RESOLVED];
    REWRITE_TAC[SOURCE_CORE] THEN ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_RESOLVING_KNOT;SOURCE_CONTAINER_HISTORY_STATE;SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE];
    ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_WHNF_FRAMES];
    ASM_MESON_TAC[Source_accepted_root_records.SOURCE_BLOCK_CONTEXT_GEOMETRY];
    ASM_MESON_TAC[Source_accepted_root_records.SOURCE_BLOCK_CONTEXT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_ACCEPTED_FORMER_BINDINGS];
    MP_TAC(SPECL[`source_zip(source_bs_members p1)(cvs:constant_val list)`;`source_core mode`;`out:kenv`;`out:kenv`;
      `p1:source_block_shape`;`(css:((constant_val#num)list)list,sorts:((klevel list)list)list)`]SOURCE_BLOCK_CTORS_DECL_SCOPE) THEN
    ASM_REWRITE_TAC[FST;GSYM ALL_MEM;SOURCE_CLOSED_WITH_PARAMS] THEN MESON_TAC[];
    MAP_EVERY X_GEN_TAC[`cs:(constant_val#num)list`;`c:constant_val#num`;`crest:kexpr`] THEN STRIP_TAC THEN
    MATCH_MP_TAC SOURCE_CHECKED_UNIFORM_CREST_PRIOR THEN
    MAP_EVERY EXISTS_TAC[`mode:source_mode`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;
      `p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`FST(c:constant_val#num)`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
let source_container_history_accepted_root_support_guards_theorems=["SOURCE_CONTAINER_HISTORY_ACCEPTED_ROOT_SUPPORT_GUARDS",SOURCE_CONTAINER_HISTORY_ACCEPTED_ROOT_SUPPORT_GUARDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED ROOT SUPPORT GUARDS VERIFIED] %s\n%!" name)source_container_history_accepted_root_support_guards_theorems;;
