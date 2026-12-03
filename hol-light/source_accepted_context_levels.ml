(* The actual checked former types supply declared-universe support for
   the entire canonical root context. No ambient valuation is restricted
   in the candidate assignment itself. *)
open Con_leche;;
open Source_opened_context_levels;;
open Source_context_declared_levels;;
open Source_generation_parameter_closure;;
open Source_projected_member_metadata;;
open Source_former_lookup;;
open Source_hole_bindings;;
open Source_parameters;;
open Source_crest_level_parameters;;
open Source_block_bindings;;
open Source_block_decl_scope;;
open Source_accepted_candidate;;
open Source_hole_annotations;;
open Source_block_telescope;;
open Source_nest_context;;
open Source_nest_records;;
open Source_constants;;
open Source_variable_context;;
open Source_class_signature_closure;;
let SOURCE_NEST_HOLES_EXPR_PARAMS = prove
 (`!ctx holes ks. ALL(source_exprParams ks)(source_ctxParams ctx) /\
   (!m cv caps. m<LENGTH(source_ctxNames ctx) /\
    source_ctxFind ctx(source_getDefault(source_ctxNames ctx)m NAnon)=SOME(CIIndAll cv caps) ==>
    source_exprParams ks(cv_type cv)) /\
   source_nestHoles ctx=SOME holes ==>
   ALL(source_exprParams ks)holes`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM ALL_EL] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `m<LENGTH(source_ctxNames ctx)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_HOLES_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`holes:kexpr list`;`m:num`]SOURCE_HOLE_ANNOTATION) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps`
   (X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `EL m(holes:kexpr list)=EFVar(source_ctxNumParams ctx+m)ty` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_EXPR_PARAMS] THEN MATCH_MP_TAC SOURCE_INST_PIS_EXPR_PARAMS THEN
  MAP_EVERY EXISTS_TAC[`source_ctxParams ctx`;`cv_type cv`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_ACCEPTED_ROOT_CONTEXT_LEVELS = prove
 (`!r env p isRec out cvs p1 ctx holes.
   source_blockLevelParams p /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,holes) ==>
   ALL(source_exprParams(source_ctxLps ctx))
    (source_variableContext(APPEND(source_ctxParams ctx)holes))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\cv. source_exprParams(source_ctxLps ctx)(cv_type cv))cvs` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
     `cvs:constant_val list`;`p1:source_block_shape`]SOURCE_CHECKED_FORMERS_DECL_SCOPE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `cv:constant_val` THEN DISCH_TAC THEN
    SUBGOAL_THEN `cv_lparams cv=source_ctxLps ctx` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_ACCEPTED_MEMBER_LEVELS THEN
      MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
       `cvs:constant_val list`;`p1:source_block_shape`;`holes:kexpr list`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    UNDISCH_TAC `ALL(\cv. source_closedWithParams(cv_lparams cv)(cv_type cv))cvs` THEN
    REWRITE_TAC[GSYM ALL_MEM;SOURCE_CLOSED_WITH_PARAMS] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_exprParams(source_ctxLps ctx))(source_ctxParams ctx)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`p1:source_block_shape`;`cvs:constant_val list`;`Env_find out`;
     `ctx:source_nest_ctx`;`holes:kexpr list`]SOURCE_BLOCK_NEST_PARAMS_RUN) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `vars:kexpr list`
     (X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC))) THEN
    MP_TAC(SPECL[`source_bs_nP p1`;`cv_type cv`;`0`;`vars:kexpr list`;`body:kexpr`;`source_ctxLps ctx`]
     SOURCE_OPEN_PIS_EXPR_PARAMS) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL[`cvs:constant_val list`;`0`;`cv:constant_val`;
         `\cv. source_exprParams(source_ctxLps ctx)(cv_type cv)`]SOURCE_NTH_OPTION_ALL) THEN
        ASM_REWRITE_TAC[];FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[GSYM(ASSUME `source_ctxParams ctx=vars`)] THEN SIMP_TAC[]];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_VARIABLE_CONTEXT_EXPR_PARAMS THEN
  REWRITE_TAC[ALL_APPEND] THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_NEST_HOLES_EXPR_PARAMS THEN EXISTS_TAC `ctx:source_nest_ctx` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC[`m:num`;`cv:constant_val`;`caps:ind_caps`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `source_ctxNames ctx=source_memberNames p1 /\ source_ctxFind ctx=Env_find out`
     STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_LAYOUT];ALL_TAC] THEN
    SUBGOAL_THEN `MEM(cv:constant_val)cvs` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_ACCEPTED_FORMER_LOOKUP THEN
      MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
       `p1:source_block_shape`;`m:num`;`caps:ind_caps`] THEN ASM_MESON_TAC[];ALL_TAC] THEN
    UNDISCH_TAC `ALL(\cv. source_exprParams(source_ctxLps ctx)(cv_type cv))cvs` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN]]);;
let SOURCE_ACCEPTED_ROOT_GSAT_LEVELS = prove
 (`!r env p isRec out cvs p1 ctx holes S cval readingEnv phi rootPhi rho.
   source_blockLevelParams p /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,holes) /\
   rootPhi=Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)) ==>
   (GSat S cval readingEnv(source_variableContext(APPEND(source_ctxParams ctx)holes))phi rho <=>
    GSat S cval readingEnv(source_variableContext(APPEND(source_ctxParams ctx)holes))rootPhi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ASSUME `rootPhi=Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx))`] THEN
  MATCH_MP_TAC SOURCE_GSAT_DECLARED_LEVELS THEN
  MATCH_MP_TAC SOURCE_ACCEPTED_ROOT_CONTEXT_LEVELS THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
   `cvs:constant_val list`;`p1:source_block_shape`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_accepted_context_levels_theorems=[
 "SOURCE_NEST_HOLES_EXPR_PARAMS",SOURCE_NEST_HOLES_EXPR_PARAMS;
 "SOURCE_ACCEPTED_ROOT_CONTEXT_LEVELS",SOURCE_ACCEPTED_ROOT_CONTEXT_LEVELS;
 "SOURCE_ACCEPTED_ROOT_GSAT_LEVELS",SOURCE_ACCEPTED_ROOT_GSAT_LEVELS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED CONTEXT LEVELS VERIFIED] %s\n%!" name)source_accepted_context_levels_theorems;;
