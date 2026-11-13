(* Actual accepted declaration/former/constructor stages provide every
   structural premise of the nonrecursive root-record theorem. *)
open Con_leche;;
open Source_constructor_indices;;
let SOURCE_BLOCK_CONTEXT_GEOMETRY = prove
 (`!p cvs find ctx hs. source_blockNestCtx p cvs find=INR(ctx,hs) ==>
   source_ctxNames ctx=source_memberNames p /\ LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx /\
   LENGTH hs=LENGTH(source_ctxNames ctx) /\ source_hiAt ctx 0=LENGTH(APPEND(source_ctxParams ctx)hs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(FST(q:kexpr list#kexpr))=source_bs_nP p` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH;PAIR];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(hs:kexpr list)=LENGTH(source_ctxNames ctx)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_HOLES_LENGTH];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_CTXNAMES;SOURCE_CTXPARAMS;SOURCE_CTXNUMPARAMS;SOURCE_HI_AT;LENGTH_APPEND;ADD_CLAUSES]);;
let SOURCE_ACCEPTED_FORMER_BINDINGS = prove
 (`!ds r pins base p isRec out cvs p1 ctx hs.
   source_checkFullFold r pins source_fullEmpty ds=INR base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) ==>
   source_boundVariables(APPEND(source_ctxParams ctx)hs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_envScoped out /\ ALL(\cv. source_closedWithParams(cv_lparams cv)(cv_type cv))cvs` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FOLD_DECL_SCOPE;SOURCE_CHECK_BLOCK_INDS_DECL_SCOPE;SOURCE_CHECKED_FORMERS_DECL_SCOPE];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_BLOCK_NEST_BINDINGS THEN MAP_EVERY EXISTS_TAC[`p1:source_block_shape`;`cvs:constant_val list`;`Env_find out`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `ALL(\cv. source_closedWithParams(cv_lparams cv)(cv_type cv))cvs` THEN
    REWRITE_TAC[GSYM ALL_MEM;SOURCE_CLOSED_WITH_PARAMS] THEN MESON_TAC[];
    UNDISCH_TAC `source_envScoped out` THEN REWRITE_TAC[SOURCE_ENV_SCOPED;SOURCE_CONSTANT_SCOPED;SOURCE_CLOSED_WITH_PARAMS] THEN
    MESON_TAC[toConstantVal]]);;
let SOURCE_ACCEPTED_NONRECURSIVE_ROOT_RECORDS = prove
 (`!ds r pins base p isRec out cvs p1 ctx hs cr css sorts mode outs st.
   source_checkFullFold r pins source_fullEmpty ds=INR base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   ALL2(ALL2(source_ctorRecordClosed(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(source_ctxNumParams ctx)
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
    source_fvarRange(cv_type(FST c))=0 /\ source_bvarBound(cv_type(FST c))=0` ASSUME_TAC THENL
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
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`mode:source_mode`]
    SOURCE_ACCEPTED_FORMERS_STRUCTURAL_CORE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`p1:source_block_shape`;`cvs:constant_val list`;`Env_find out`;`ctx:source_nest_ctx`;`hs:kexpr list`]
    SOURCE_BLOCK_CONTEXT_GEOMETRY) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_boundVariables(APPEND(source_ctxParams ctx)hs)` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL[`ds:kdeclaration list`;`r:source_calls`;`pins:nat_pin_set list`;`base:source_full_env`;
     `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`]
     SOURCE_ACCEPTED_FORMER_BINDINGS) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`css:((constant_val#num)list)list`;`ctx:source_nest_ctx`;`source_core mode`;`out:kenv`;`hs:kexpr list`;
    `p1:source_block_shape`;`source_emptyNestState`;`outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`]
    SOURCE_RAW_NONRECURSIVE_ROOT_CLOSED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES;LENGTH_APPEND]]);;
let source_accepted_root_records_theorems=[
 "SOURCE_BLOCK_CONTEXT_GEOMETRY",SOURCE_BLOCK_CONTEXT_GEOMETRY;
 "SOURCE_ACCEPTED_FORMER_BINDINGS",SOURCE_ACCEPTED_FORMER_BINDINGS;
 "SOURCE_ACCEPTED_NONRECURSIVE_ROOT_RECORDS",SOURCE_ACCEPTED_NONRECURSIVE_ROOT_RECORDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ACCEPTED ROOT RECORDS VERIFIED] %s\n%!" name)source_accepted_root_records_theorems;;
