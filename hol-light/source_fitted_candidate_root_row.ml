(* The selected current datum identifies the actual root member row.
   An outside-major branch cannot select a name from the checked current group. *)
open Con_leche;;
open Source_major_ctor_source;;
open Source_stored_lfp_shape;;
open Source_ctor_position_metadata;;
open Source_erased_ctor_positions;;
let SOURCE_FITTED_CURRENT_MAJOR_ROW = prove
 (`!D r fe p isRec q major m.
   source_checkBlockPass r fe p isRec=INR q /\
   source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major /\
   source_lfpTableShape D /\ source_lfpNames D=source_memberNames(source_passShape q) /\
   source_nthOption(source_lfpNames D)m=SOME(source_majorInd major) ==>
   source_majorMember major=SOME m /\ m<LENGTH(source_bs_members(source_passShape q)) /\
   source_majorCtors major=source_ms_ctors(source_blockMemberAt(source_passShape q)m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nameNodup(source_memberNames(source_passShape q))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_TABLE_SHAPE];ALL_TAC] THEN
  SUBGOAL_THEN `source_findIndex(source_majorInd major)(source_memberNames(source_passShape q))=SOME m` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NTH_FIND_INDEX THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[GSYM(ASSUME `source_lfpNames D=source_memberNames(source_passShape q)`)] THEN
     FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(ISPEC `source_majorMember major`(cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `i:num` ASSUME_TAC)) THENL
   [UNDISCH_TAC `source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major` THEN
    ASM_REWRITE_TAC[SOURCE_MAJOR_CTOR_SOURCE;distinctness "option"];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_memberNames(source_passShape q))i=SOME(source_majorInd major)` ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[SOURCE_MAJOR_CTOR_SOURCE;ASSUME `source_majorMember major=SOME i`]
     (ASSUME `source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major`)) THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);ALL_TAC] THEN
  SUBGOAL_THEN `(i:num)=m` SUBST_ALL_TAC THENL
   [MP_TAC(SPECL[`source_memberNames(source_passShape q)`;`source_majorInd major`;`i:num`]SOURCE_NTH_FIND_INDEX) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[injectivity "option"] THEN MESON_TAC[]];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_PASS_OWN_MAJOR_ROW THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_fitted_candidate_root_row_theorems=[
 "SOURCE_FITTED_CURRENT_MAJOR_ROW",SOURCE_FITTED_CURRENT_MAJOR_ROW];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED CANDIDATE ROOT ROW VERIFIED] %s\n%!" name)source_fitted_candidate_root_row_theorems;;
