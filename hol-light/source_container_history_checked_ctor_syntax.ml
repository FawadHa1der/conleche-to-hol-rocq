(* The preceding accepted environment may contain earlier generated recursors.
   Its actual historical checker services are used throughout this proof. *)
(* The real declaration, uniformity and prior-fold checks supply the two
   distinct syntax facts. Raw support is checked at the former stage;
   only the canonical crest is pulled back to the frozen prior stage. *)
open Con_leche;;
open Source_container_history_services;;
open Source_accepted_root_records;;
open Source_declaration_checks;;
open Source_full_table_names;;
open Source_container_history_resolution_fold_services;;
open Source_nest_root;;
open Source_resolution_ctor_checks;;
open Source_uniform_crest_support;;
open Source_container_history_state;;
open Source_container_history_state;;
open Source_container_ctor_history_install;;
open Source_stored_ctor_syntax;;
open Source_container_history_accepted_recursive_support;;
let SOURCE_CONTAINER_HISTORY_CHECKED_CTOR_RAW_SYNTAX = prove
 (`!r env cv. source_checkConstantVal r env cv=INR T ==> source_lfpCtorRawSyntax cv`,
  REWRITE_TAC[SOURCE_LFP_CTOR_RAW_SYNTAX] THEN
  MESON_TAC[SOURCE_CHECK_CONSTANT_SCOPE;SOURCE_CHECK_CONSTANT_RUN]);;
let SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_CANONICAL_SUPPORT = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode cv nf cs.
   source_containerHistoryState S cval(source_flattenEnv base) /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestUniform ctx css=INR T /\ MEM cs css /\ MEM(cv,nf)cs ==>
   source_lfpCtorRawSyntax cv /\
   (!crest. source_nestRootCanon ctx cv=SOME crest ==> source_constsResolve(source_flattenEnv base)crest)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkConstantVal(source_core mode)out cv=INR T /\ source_nestUniformOk ctx cv`
    STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_zip(source_bs_members p1)(cvs:constant_val list)`;`source_core mode`;`out:kenv`;`out:kenv`;
      `p1:source_block_shape`;`(css:((constant_val#num)list)list,sorts:((klevel list)list)list)`]SOURCE_BLOCK_CTORS_VALIDATED) THEN
    ASM_REWRITE_TAC[FST] THEN UNDISCH_TAC `source_nestUniform ctx css=INR T` THEN
    REWRITE_TAC[SOURCE_NEST_UNIFORM_RUN;GSYM ALL_MEM] THEN ASM_MESON_TAC[FST];ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_CHECKED_CTOR_RAW_SYNTAX];ALL_TAC] THEN
  X_GEN_TAC `crest:kexpr` THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_CHECKED_UNIFORM_CANON_PRIOR THEN
  MAP_EVERY EXISTS_TAC[`mode:source_mode`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;
    `p1:source_block_shape`;`ctx:source_nest_ctx`;`cv:constant_val`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_FULL_FOLD_PROJECTION_NAMES];
    ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_FOLD_RESOLUTION_METADATA];
    ASM_MESON_TAC[Source_accepted_root_records.SOURCE_BLOCK_CONTEXT_GEOMETRY]]);;
let source_container_history_checked_ctor_syntax_theorems=[
 "SOURCE_CONTAINER_HISTORY_CHECKED_CTOR_RAW_SYNTAX",SOURCE_CONTAINER_HISTORY_CHECKED_CTOR_RAW_SYNTAX;
 "SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_CANONICAL_SUPPORT",SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_CANONICAL_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CHECKED CTOR SYNTAX VERIFIED] %s\n%!" name)source_container_history_checked_ctor_syntax_theorems;;
