(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_root_records;;
open Source_anyfuel_container_history_resolution_fold_services;;
open Source_anyfuel_full_table_names;;
open Source_anyfuel_prefix;;
open Source_anyfuel_uniform_crest_support;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_recursive_support;;
open Source_container_history_checked_ctor_syntax;;
open Source_container_history_resolution_fold_services;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_declaration_checks;;
open Source_full_table_names;;
open Source_nest_root;;
open Source_resolution_ctor_checks;;
open Source_stored_ctor_syntax;;
open Source_uniform_crest_support;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_CTOR_CANONICAL_SUPPORT = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel cv nf cs.
   source_containerHistoryState S cval(source_flattenEnv base) /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestUniform ctx css=INR T /\ MEM cs css /\ MEM(cv,nf)cs ==>
   source_lfpCtorRawSyntax cv /\
   (!crest. source_nestRootCanon ctx cv=SOME crest ==> source_constsResolve(source_flattenEnv base)crest)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkConstantVal(source_pureKnot mode anyFuel)out cv=INR T /\ source_nestUniformOk ctx cv`
    STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_zip(source_bs_members p1)(cvs:constant_val list)`;`source_pureKnot mode anyFuel`;`out:kenv`;`out:kenv`;
      `p1:source_block_shape`;`(css:((constant_val#num)list)list,sorts:((klevel list)list)list)`]SOURCE_BLOCK_CTORS_VALIDATED) THEN
    ASM_REWRITE_TAC[FST] THEN UNDISCH_TAC `source_nestUniform ctx css=INR T` THEN
    REWRITE_TAC[SOURCE_NEST_UNIFORM_RUN;GSYM ALL_MEM] THEN ASM_MESON_TAC[FST];ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_CHECKED_CTOR_RAW_SYNTAX];ALL_TAC] THEN
  X_GEN_TAC `crest:kexpr` THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_ANYFUEL_CHECKED_UNIFORM_CANON_PRIOR THEN
  MAP_EVERY EXISTS_TAC[`mode:source_mode`;`anyFuel:num`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;
    `p1:source_block_shape`;`ctx:source_nest_ctx`;`cv:constant_val`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_ANYFUEL_FULL_FOLD_PROJECTION_NAMES];
    ASM_MESON_TAC[SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_FOLD_RESOLUTION_METADATA];
    ASM_MESON_TAC[Source_accepted_root_records.SOURCE_BLOCK_CONTEXT_GEOMETRY]]);;
let source_anyfuel_container_history_checked_ctor_syntax_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_CTOR_CANONICAL_SUPPORT",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_CTOR_CANONICAL_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_checked_ctor_syntax_theorems;;
