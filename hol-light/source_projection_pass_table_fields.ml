(* Computational field laws for the literal accepted-pass table fold.
   Each inserted row is traced back to its executed constructor check;
   earlier rows retain their already constructed equations. *)
open Con_leche;;
open Source_projection_pass_field_entry;;
open Source_projection_table_step;;
open Source_projection_table_growth;;
open Source_table_field_laws;;
open Source_table_graded_transfer;;
open Source_projection_install;;
open Source_block_table_invariant;;
open Source_lambda;;
open Source_resolution_reading;;
let SOURCE_PASS_TABLE_STEP_FIELDS = prove
 (`!S priorval normalval iws r base p isRec q ctx hs outs st cval ms ctors sortss fe out.
   SetTheory S /\ source_checkBlockPass r base p isRec=INR q /\
   source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx(source_passShape q)(source_passFormers q)
    (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,hs) /\
   source_nestRoot r(source_flattenEnv(source_passEnv q))ctx hs(source_passCtors q)
    source_emptyNestState=INR(outs,st) /\
   MEM(ms,ctors,sortss)(source_zip(source_bs_members(source_passShape q))
    (source_zip(source_passCtors q)(source_passSorts q))) /\
   source_retainedNames
    (source_recordedCtorReadings S priorval(source_flattenEnv base)normalval
      (source_flattenEnv(source_passEnv q))ctx iws(source_passShape q)outs)
    (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)
      (source_flattenEnv(source_passEnv q)))cval(source_flattenEnv fe) /\
   source_projectionFields S cval(source_flattenEnv fe) /\
   source_tableStep(source_passShape q)ms ctors sortss fe=INR out ==>
   source_projectionFields S cval(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctors:(constant_val#num)list`;`sortss:(klevel list)list`;`source_passShape q`;
    `ms:source_member_shape`;`fe:source_full_env`;`out:source_full_env`]SOURCE_TABLE_STEP_EXACT_EFFECT) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num`(X_CHOOSE_THEN `sorts:klevel list` STRIP_ASSUME_TAC)))) THENL
   [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  UNDISCH_TAC `source_checkStructProjTable(cv_name(source_ms_cvT ms))(cv_name cv)
    (source_blockLps(source_passShape q))(source_bs_nP(source_passShape q))nf(source_bs_resSort(source_passShape q))
    (source_structProjGuards(cv_type cv)(source_bs_nP(source_passShape q))nf sorts)cv fe=INR out` THEN
  REWRITE_TAC[SOURCE_STRUCT_PROJ_TABLE_RUN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `bodies:kexpr list` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_FULL_ADD_TABLE_FIELDS THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`normalval:kname->(kname->num)->V`;
    `iws:(kname->num)->num->num`;`r:source_calls`;`base:source_full_env`;`p:source_block_shape`;
    `isRec:bool`;`q:source_block_pass`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`;
    `cval:kname->(kname->num)->V`;`source_flattenEnv fe`;`ms:source_member_shape`;
    `cv:constant_val`;`nf:num`;`sorts:klevel list`]SOURCE_PASS_TABLE_FIELD_ENTRY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL[`cv_name(source_ms_cvT ms)`;`source_blockLps(source_passShape q)`;
    `source_bs_resSort(source_passShape q)`;`bodies:kexpr list`;
    `source_structProjGuards(cv_type cv)(source_bs_nP(source_passShape q))nf sorts`;`i:num`]) THEN
  REWRITE_TAC[]);;
let SOURCE_PASS_BLOCK_TABLE_FIELDS = prove
 (`!entries S priorval normalval iws r base p isRec q ctx hs outs st cval fe out.
   SetTheory S /\ source_checkBlockPass r base p isRec=INR q /\
   source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx(source_passShape q)(source_passFormers q)
    (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,hs) /\
   source_nestRoot r(source_flattenEnv(source_passEnv q))ctx hs(source_passCtors q)
    source_emptyNestState=INR(outs,st) /\
   ALL(\entry. MEM entry(source_zip(source_bs_members(source_passShape q))
    (source_zip(source_passCtors q)(source_passSorts q))))entries /\
   source_retainedNames
    (source_recordedCtorReadings S priorval(source_flattenEnv base)normalval
      (source_flattenEnv(source_passEnv q))ctx iws(source_passShape q)outs)
    (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)
      (source_flattenEnv(source_passEnv q)))cval(source_flattenEnv fe) /\
   source_projectionFields S cval(source_flattenEnv fe) /\
   source_checkBlockTables(source_passShape q)entries fe=INR out ==>
   source_projectionFields S cval(source_flattenEnv out)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_BLOCK_TABLES;injectivity "sum"] THEN MESON_TAC[];ALL_TAC] THEN
  SPEC_TAC(`h:source_member_shape#(constant_val#num)list#(klevel list)list`,
    `h:source_member_shape#(constant_val#num)list#(klevel list)list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC[`ms:source_member_shape`;`ctors:(constant_val#num)list`;`sortss:(klevel list)list`] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  UNDISCH_TAC `source_checkBlockTables(source_passShape q)(CONS(ms,ctors,sortss)t)fe=INR out` THEN
  REWRITE_TAC[SOURCE_BLOCK_TABLES_STEP;SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `mid:source_full_env` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_projectionFields S cval(source_flattenEnv mid)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`normalval:kname->(kname->num)->V`;
      `iws:(kname->num)->num->num`;`r:source_calls`;`base:source_full_env`;`p:source_block_shape`;
      `isRec:bool`;`q:source_block_pass`;`ctx:source_nest_ctx`;`hs:kexpr list`;
      `outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`;
      `cval:kname->(kname->num)->V`;`ms:source_member_shape`;`ctors:(constant_val#num)list`;
      `sortss:(klevel list)list`;`fe:source_full_env`;`mid:source_full_env`]SOURCE_PASS_TABLE_STEP_FIELDS) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `env_consts(source_flattenEnv mid)=env_consts(source_flattenEnv fe)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_TABLE_STEP_GROWTH];ALL_TAC] THEN
  SUBGOAL_THEN `source_retainedNames
    (source_recordedCtorReadings S priorval(source_flattenEnv base)normalval
      (source_flattenEnv(source_passEnv q))ctx iws(source_passShape q)outs)
    (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)
      (source_flattenEnv(source_passEnv q)))cval(source_flattenEnv mid)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_RETAINED_NAMES] THEN ASM_SIMP_TAC[SOURCE_TABLE_FIND_SAME_CONSTANTS] THEN
    ASM_MESON_TAC[SOURCE_RETAINED_NAMES];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`normalval:kname->(kname->num)->V`;
    `iws:(kname->num)->num->num`;`r:source_calls`;`base:source_full_env`;`p:source_block_shape`;
    `isRec:bool`;`q:source_block_pass`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`;
    `cval:kname->(kname->num)->V`;`mid:source_full_env`;`out:source_full_env`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;
let source_projection_pass_table_fields_theorems=[
 "SOURCE_PASS_TABLE_STEP_FIELDS",SOURCE_PASS_TABLE_STEP_FIELDS;
 "SOURCE_PASS_BLOCK_TABLE_FIELDS",SOURCE_PASS_BLOCK_TABLE_FIELDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION PASS TABLE FIELDS VERIFIED] %s\n%!" name)source_projection_pass_table_fields_theorems;;
