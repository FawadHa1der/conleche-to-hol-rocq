(* Actual block context construction and positivity execution supply the
   normalized-table closure needed by accepted generator input validation. *)
open Con_leche;;
open Source_range_root_state;;
open Source_generation_parameter_closure;;
open Source_block_crest;;
open Source_block_range_context;;
let SOURCE_BLOCK_POSITIVITY_RANGE_TABLE = prove
 (`!r env stored p cvs css kinds normals st.
   source_whnfFrames r env /\ source_envScoped stored /\
   ALL(\cv. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0)cvs /\
   ALL(ALL(\ca. source_fvarRange(cv_type(FST ca))=0 /\ source_bvarBound(cv_type(FST ca))=0))css /\
   source_checkBlockPositivity r env(Env_find stored)p cvs css=INR(kinds,(normals,st)) ==>
   source_nfsRange(source_bs_nP p) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`Env_find stored`;`p:source_block_shape`;`cvs:constant_val list`;
    `css:((constant_val#num)list)list`;`kinds:((source_nest_kind list)list)list`;`normals:(kexpr list)list`;`st:source_nest_state`]
    SOURCE_BLOCK_POSITIVITY_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `holes:kexpr list`
    (X_CHOOSE_THEN `outs:((source_nest_kind list#kexpr)list)list` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_ctxFind ctx=Env_find stored` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN;SOURCE_CTXFIND];ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxNumParams ctx=source_bs_nP p` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_PARAMETER_COUNT];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. source_fvarRange a<=source_ctxNumParams ctx)(source_ctxParams ctx)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_PARAMETER_RANGE];ALL_TAC] THEN
  MP_TAC(SPECL[`css:((constant_val#num)list)list`;`r:source_calls`;`env:kenv`;`stored:kenv`;`ctx:source_nest_ctx`;
    `holes:kexpr list`;`source_emptyNestState`;`(outs:((source_nest_kind list#kexpr)list)list,st:source_nest_state)`]
    SOURCE_NEST_ROOT_RANGE_STATE) THEN
  ASM_REWRITE_TAC[SOURCE_NFS_RANGE_EMPTY;SND] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC[`ca:constant_val#num`;`crest:kexpr`] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`p:source_block_shape`;`cvs:constant_val list`;`Env_find stored`;`ctx:source_nest_ctx`;`holes:kexpr list`;
    `source_instantiateLevels(cv_lparams(FST(ca:constant_val#num)))(MAP LParam(source_ctxLps ctx))(cv_type(FST ca))`;
    `crest:kexpr`]SOURCE_BLOCK_CREST_FRAME) THEN
  ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[ALL_MEM];
      ASM_MESON_TAC[SOURCE_SCOPE_DECLARATION;SOURCE_CLOSED_WITH_PARAMS;toConstantVal];
      ASM_MESON_TAC[ALL_MEM;SOURCE_FLAT_MEMBER];
      ASM_MESON_TAC[ALL_MEM;SOURCE_FLAT_MEMBER]];
    MESON_TAC[]]);;
let source_range_block_state_theorems=[
 "SOURCE_BLOCK_POSITIVITY_RANGE_TABLE",SOURCE_BLOCK_POSITIVITY_RANGE_TABLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RANGE BLOCK STATE VERIFIED] %s\n%!" name)source_range_block_state_theorems;;
