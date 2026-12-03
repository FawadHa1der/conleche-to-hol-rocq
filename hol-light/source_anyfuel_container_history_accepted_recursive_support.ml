(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_container_history_resolution_fold_services;;
open Source_anyfuel_full_table_names;;
open Source_anyfuel_prefix;;
open Source_anyfuel_uniform_crest_support;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_field_names;;
open Source_container_history_accepted_recursive_support;;
open Source_container_history_resolution_fold_services;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_full_table_names;;
open Source_knot;;
open Source_nest_root;;
open Source_resolution_ctor_checks;;
open Source_resolution_formers;;
open Source_uniform_crest_support;;
open Source_uniform_record_support;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_RECORD_SUPPORT = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel outs st.
   source_containerHistoryState S cval(source_flattenEnv base) /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestUniform ctx css=INR T /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   ALL2(ALL2(\c:constant_val#num. \q:source_nest_kind list#kexpr.
     source_constsResolve(source_flattenEnv base)(SND q)))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN `source_storedResolved(source_flattenEnv base)(source_flattenEnv base) /\
    source_resolutionProjections(source_flattenEnv base)(source_flattenEnv base) /\
    source_resolutionInstalledHeads(source_flattenEnv base)(source_flattenEnv base)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_FOLD_RESOLUTION_METADATA];ALL_TAC] THEN
  SUBGOAL_THEN `source_projectionNames(source_flattenEnv base)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ANYFUEL_FULL_FOLD_PROJECTION_NAMES];ALL_TAC] THEN
  SUBGOAL_THEN `!cs:(constant_val#num)list. !c:constant_val#num. MEM cs css /\ MEM c cs ==>
    source_checkConstantVal(source_pureKnot mode anyFuel)out(FST c)=INR T /\ source_nestUniformOk ctx(FST c)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_zip(source_bs_members p1)(cvs:constant_val list)`;`source_pureKnot mode anyFuel`;`out:kenv`;`out:kenv`;
      `p1:source_block_shape`;`(css:((constant_val#num)list)list,sorts:((klevel list)list)list)`]SOURCE_BLOCK_CTORS_VALIDATED) THEN
    ASM_REWRITE_TAC[FST] THEN UNDISCH_TAC `source_nestUniform ctx css=INR T` THEN
    REWRITE_TAC[SOURCE_NEST_UNIFORM_RUN;GSYM ALL_MEM] THEN MESON_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_UNIFORM_ROOT_RECORD_SUPPORT THEN
  MAP_EVERY EXISTS_TAC[`source_pureKnot mode anyFuel`;`out:kenv`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `source_emptyNestState`;`st:source_nest_state`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_CORE] THEN ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_RESOLVING_KNOT;SOURCE_CONTAINER_HISTORY_STATE;SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE];
    MAP_EVERY X_GEN_TAC[`cs:(constant_val#num)list`;`c:constant_val#num`;`crest:kexpr`] THEN STRIP_TAC THEN
    MATCH_MP_TAC SOURCE_ANYFUEL_CHECKED_UNIFORM_CREST_PRIOR THEN
    MAP_EVERY EXISTS_TAC[`mode:source_mode`;`anyFuel:num`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;
      `p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`FST(c:constant_val#num)`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
let source_anyfuel_container_history_accepted_recursive_support_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_RECORD_SUPPORT",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_RECORD_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_accepted_recursive_support_theorems;;
