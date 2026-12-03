(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_recursive_results;;
open Source_accepted_root_records;;
open Source_anyfuel_accepted_root_records;;
open Source_anyfuel_accepted_structural;;
open Source_anyfuel_prefix;;
open Source_block_decl_scope;;
open Source_block_shape;;
open Source_constants;;
open Source_constructor_indices;;
open Source_crest_bindings;;
open Source_former_results;;
open Source_gap_operations;;
open Source_nest_records;;
open Source_projection_run;;
open Source_recursive_result_records;;

let SOURCE_ANYFUEL_ACCEPTED_RECURSIVE_RESULT_RECORDS = prove
 (`!ds r pins base p isRec out cvs p1 ctx hs cr css sorts mode anyFuel outs st.
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   ALL2(ALL2(source_resultRecordClosed(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(source_ctxNumParams ctx)
     (source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))))(MAP source_ms_ctors(source_bs_members p1))outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(source_bs_members p1)=LENGTH(cvs:constant_val list)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`source_flattenEnv base`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
      `cvs:constant_val list`;`p1:source_block_shape`]SOURCE_BLOCK_INDS_NAMES) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SOURCE_BLOCK_MEMBER_NAMES] THEN MESON_TAC[LENGTH_MAP];ALL_TAC] THEN
  SUBGOAL_THEN `(css:((constant_val#num)list)list)=MAP source_ms_ctors(source_bs_members p1)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`cr:source_calls`;`out:kenv`;`out:kenv`;`p1:source_block_shape`;`cvs:constant_val list`;
      `(css:((constant_val#num)list)list,sorts:((klevel list)list)list)`]SOURCE_CHECKED_CTOR_ROWS) THEN ASM_REWRITE_TAC[FST];ALL_TAC] THEN
  SUBGOAL_THEN `!cs c. MEM cs(css:((constant_val#num)list)list) /\ MEM c cs ==>
    (?ms. MEM ms(source_bs_members p1) /\ MEM c(source_ms_ctors ms)) /\
    source_fvarRange(cv_type(FST c))=0 /\ source_bvarBound(cv_type(FST c))=0` (LABEL_TAC "raw_closed") THENL
   [SUBGOAL_THEN `ALL(ALL(\c. source_closedWithParams(cv_lparams(FST c))(cv_type(FST c))))(css:((constant_val#num)list)list)` ASSUME_TAC THENL
     [MP_TAC(SPECL[`source_zip(source_bs_members p1)(cvs:constant_val list)`;`cr:source_calls`;`out:kenv`;`out:kenv`;`p1:source_block_shape`;
       `(css:((constant_val#num)list)list,sorts:((klevel list)list)list)`]SOURCE_BLOCK_CTORS_DECL_SCOPE) THEN ASM_REWRITE_TAC[FST];ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC[`cs:(constant_val#num)list`;`c:constant_val#num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `source_closedWithParams(cv_lparams(FST(c:constant_val#num)))(cv_type(FST c))` ASSUME_TAC THENL
     [UNDISCH_TAC `ALL(ALL(\c. source_closedWithParams(cv_lparams(FST c))(cv_type(FST c))))(css:((constant_val#num)list)list)` THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `cs:(constant_val#num)list`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `c:constant_val#num`) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `MEM(cs:(constant_val#num)list)css` THEN ASM_REWRITE_TAC[MEM_MAP] THEN
      DISCH_THEN(X_CHOOSE_THEN `ms:source_member_shape` STRIP_ASSUME_TAC) THEN EXISTS_TAC `ms:source_member_shape` THEN ASM_MESON_TAC[];
      UNDISCH_TAC `source_closedWithParams(cv_lparams(FST(c:constant_val#num)))(cv_type(FST c))` THEN
      REWRITE_TAC[SOURCE_CLOSED_WITH_PARAMS] THEN MESON_TAC[]];ALL_TAC] THEN
  MP_TAC(SPECL[`ds:kdeclaration list`;`r:source_calls`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`mode:source_mode`;`anyFuel:num`]
    SOURCE_ANYFUEL_ACCEPTED_FORMERS_STRUCTURAL_CORE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`p1:source_block_shape`;`cvs:constant_val list`;`Env_find out`;`ctx:source_nest_ctx`;`hs:kexpr list`]
    SOURCE_BLOCK_CONTEXT_GEOMETRY) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_boundVariables(APPEND(source_ctxParams ctx)hs)` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL[`ds:kdeclaration list`;`r:source_calls`;`pins:nat_pin_set list`;`base:source_full_env`;
     `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`]
     SOURCE_ANYFUEL_ACCEPTED_FORMER_BINDINGS) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`css:((constant_val#num)list)list`;`source_pureKnot mode anyFuel`;`out:kenv`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `source_emptyNestState`;`outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`] SOURCE_NEST_ROOT_RESULTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_STRUCTURAL_WHNF_FRAMES THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC[`cs:(constant_val#num)list`;`c:constant_val#num`;`crest:kexpr`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `source_fvarRange(cv_type(FST(c:constant_val#num)))=0 /\
        source_bvarBound(cv_type(FST c))=0` STRIP_ASSUME_TAC THENL
       [USE_THEN "raw_closed" (MP_TAC o SPECL[`cs:(constant_val#num)list`;`c:constant_val#num`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[];MESON_TAC[]];ALL_TAC] THEN
      MP_TAC(SPECL[`source_ctxNames ctx`;`MAP LParam(source_ctxLps ctx)`;`source_ctxParams ctx`;`hs:kexpr list`;
        `source_instantiateLevels(cv_lparams(FST(c:constant_val#num)))(MAP LParam(source_ctxLps ctx))(cv_type(FST c))`;
        `crest:kexpr`] SOURCE_CREST_FRAME) THEN
      ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND;LE_0]];
    ASM_REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES;LENGTH_APPEND]]);;
let source_anyfuel_accepted_recursive_results_theorems=[
 "SOURCE_ANYFUEL_ACCEPTED_RECURSIVE_RESULT_RECORDS",SOURCE_ANYFUEL_ACCEPTED_RECURSIVE_RESULT_RECORDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_accepted_recursive_results_theorems;;
