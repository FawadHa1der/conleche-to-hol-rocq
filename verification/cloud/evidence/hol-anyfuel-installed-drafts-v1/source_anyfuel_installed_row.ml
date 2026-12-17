(* The selected row installs its exact CIRec and its level-instantiated reading. Uncompiled source draft. *)
open Con_leche;;
open Source_rec_names_accepted;;
open Source_rec_value_lookup;;
open Source_graph_rec_assignment;;

let SOURCE_ANYFUEL_INSTALLED_ROW_READING = prove
 (`!S cval env blocks g q mode anyFuel nested block rows j row phi rho us.
 let finalEnv=source_consBlockRecsT(Env_find env)(source_passShape q)0 rows env in
 let finalval=source_graphRecReadings S cval env blocks g(source_passReading q)rows in
 let psi=Level_substFn phi(cv_lparams(FST row))us in
 source_genRecCheck(source_pureKnot mode anyFuel)env(source_passShape q)nested
    (source_passParams q)(source_passTable q)(source_passReading q)(source_passClasses q)
    (source_passFormers q)block=INR rows /\
 source_nthOption rows j=SOME row ==>
 Env_find finalEnv(cv_name(FST row))=
   SOME(CIRec(FST row)(source_majorIdxAt(source_passShape q)j)(source_rulePrefixAt(source_passShape q)j)
    (source_tgtStoredRules(Env_find env)(FST row)(source_rulePrefixAt(source_passShape q)j)
     (FST(SND row))(SND(SND row)))) /\
 interp S finalval finalEnv(EConst(cv_name(FST row))us)phi rho=
  source_graphRecAssignment S cval env blocks g(source_passReading q)j(FST row)psi`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP SOURCE_GEN_REC_NAMES_NODUP) ASSUME_TAC) THEN
  MP_TAC(SPECL[`rows:(constant_val#source_target_major#kexpr list)list`;
    `Env_find env`;
    `source_passShape q`;
    `0`;
    `env:kenv`;
    `j:num`;
    `row:constant_val#source_target_major#kexpr list`]SOURCE_RECS_LOOKUP_INDEX) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN(fun th -> CONJ_TAC THENL [ACCEPT_TAC th;ASSUME_TAC th]) THEN
  MP_TAC(SPECL[`S:st_ops`;
    `source_graphRecReadings S cval env blocks g(source_passReading q)rows`;
    `source_consBlockRecsT(Env_find env)(source_passShape q)0 rows env`;
    `phi:kname->num`;
    `rho:num->V`;
    `cv_name(FST(row:constant_val#source_target_major#kexpr list))`;
    `us:klevel list`;
    `CIRec(FST(row:constant_val#source_target_major#kexpr list))(source_majorIdxAt(source_passShape q)j)(source_rulePrefixAt(source_passShape q)j)
    (source_tgtStoredRules(Env_find env)(FST row)(source_rulePrefixAt(source_passShape q)j)
     (FST(SND row))(SND(SND row)))`]INTERP_ECONST_SOME) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[toConstantVal] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SOURCE_GRAPH_REC_READINGS] THEN
  MP_TAC(SPECL[`rows:(constant_val#source_target_major#kexpr list)list`;
    `0`;
    `source_graphRecAssignment S cval env blocks g(source_passReading q)`;
    `cval:kname->(kname->num)->V`;
    `j:num`;
    `row:constant_val#source_target_major#kexpr list`;
    `Level_substFn phi(cv_lparams(FST(row:constant_val#source_target_major#kexpr list)))us`]SOURCE_REC_READINGS_INDEX) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[ADD_CLAUSES]);;

let source_anyfuel_installed_row_theorems=[
 "SOURCE_ANYFUEL_INSTALLED_ROW_READING",SOURCE_ANYFUEL_INSTALLED_ROW_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL INSTALLED ROW VERIFIED] %s\n%!" name)source_anyfuel_installed_row_theorems;;
