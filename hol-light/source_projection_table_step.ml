(* Keep the singleton/index tests of the literal block table step.  The
   unrestricted effect theorem deliberately forgets these inputs. *)
open Con_leche;;
open Source_projection_install;;
open Source_table_records;;
open Source_block_table_invariant;;
open Source_projection_table_native;;
open Source_table_graded_transfer;;
open Source_basis_grading;;
let SOURCE_TABLE_STEP_EXACT_EFFECT = prove
 (`!ctors sortss p ms fe out. source_tableStep p ms ctors sortss fe=INR out ==>
   out=fe \/ ?cv nf sorts.
    ctors=[(cv,nf)] /\ sortss=[sorts] /\ source_ms_nIdx ms=0 /\
    source_checkStructProjTable(cv_name(source_ms_cvT ms))(cv_name cv)(source_blockLps p)(source_bs_nP p)nf(source_bs_resSort p)
     (source_structProjGuards(cv_type cv)(source_bs_nP p)nf sorts)cv fe=INR out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_TABLE_STEP;injectivity "sum"] THEN MESON_TAC[];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `h:constant_val#num`(cases "prod")) THEN
  STRUCT_CASES_TAC(ISPEC `t:(constant_val#num)list`(cases "list")) THENL
   [ALL_TAC;REWRITE_TAC[SOURCE_TABLE_STEP;injectivity "sum"] THEN MESON_TAC[]] THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_TABLE_STEP;injectivity "sum"] THEN MESON_TAC[];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `t':(klevel list)list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_TABLE_STEP] THEN REPEAT GEN_TAC THENL
   [TRY COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum"] THEN MESON_TAC[];
    REWRITE_TAC[injectivity "sum"] THEN MESON_TAC[]]);;
let SOURCE_TABLE_STEP_NATIVE_TRANSFER = prove
 (`!S D cval p ms ctors sortss fe out.
   source_lfpFormerRecord S D(source_flattenEnv fe)cval /\
   source_lfpConstructorDomains S D(source_flattenEnv fe) /\
   source_lfpCtorSyntax D(source_flattenEnv fe) /\
   source_lfpCtorParameters S D cval(source_flattenEnv fe) /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval(source_flattenEnv fe) /\
   source_tableStep p ms ctors sortss fe=INR out ==>
   source_lfpFormerRecord S D(source_flattenEnv out)cval /\
   source_lfpConstructorDomains S D(source_flattenEnv out) /\
   source_lfpCtorSyntax D(source_flattenEnv out) /\
   source_lfpCtorParameters S D cval(source_flattenEnv out) /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval(source_flattenEnv out) /\
   GradedTransfer S cval(source_flattenEnv fe)cval(source_flattenEnv out) /\
   (!n. Env_find(source_flattenEnv out)n=Env_find(source_flattenEnv fe)n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctors:(constant_val#num)list`;`sortss:(klevel list)list`;`p:source_block_shape`;
    `ms:source_member_shape`;`fe:source_full_env`;`out:source_full_env`]SOURCE_TABLE_STEP_EXACT_EFFECT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num`(X_CHOOSE_THEN `sorts:klevel list` STRIP_ASSUME_TAC)))) THENL
   [ASM_REWRITE_TAC[GradedTransfer];ALL_TAC] THEN
  UNDISCH_TAC `source_checkStructProjTable(cv_name(source_ms_cvT ms))(cv_name cv)(source_blockLps p)(source_bs_nP p)nf(source_bs_resSort p)
     (source_structProjGuards(cv_type cv)(source_bs_nP p)nf sorts)cv fe=INR out` THEN
  REWRITE_TAC[SOURCE_STRUCT_PROJ_TABLE_RUN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `bodies:kexpr list` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cval:kname->(kname->num)->V`;`fe:source_full_env`;
    `SourceProjTable(cv_name(source_ms_cvT ms))(source_blockLps p)(source_bs_nP p)(cv_name cv)nf(source_bs_resSort p)bodies
     (source_structProjGuards(cv_type cv)(source_bs_nP p)nf sorts)`]SOURCE_FULL_ADD_TABLE_NATIVE) THEN
  ASM_REWRITE_TAC[SOURCE_FULL_ADD_TABLE_GRADED_TRANSFER;SOURCE_FLATTEN_ENV;ENV_FIND;env_consts;
    SOURCE_FULL_ADD_TABLE;SOURCE_FULL_CONSTS]);;
let source_projection_table_step_theorems=[
 "SOURCE_TABLE_STEP_EXACT_EFFECT",SOURCE_TABLE_STEP_EXACT_EFFECT;
 "SOURCE_TABLE_STEP_NATIVE_TRANSFER",SOURCE_TABLE_STEP_NATIVE_TRANSFER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION TABLE STEP VERIFIED] %s\n%!" name)source_projection_table_step_theorems;;
