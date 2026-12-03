(* The executed outside-major occurrence guard selects a prior stored
   record. Its complete metadata then retains the exact container query. *)
open Con_leche;;
open Source_class_seed_positive;;
open Source_container_lfp_state;;
open Source_positive_container_coverage;;
open Source_pass_container_retained;;
open Source_major_ctor_source;;
open Source_eta_names_block;;
open Source_group_former_lookup;;
open Source_nest_context;;
open Source_nest_records;;
open Source_basis_native;;
open Source_target_major;;
open Source_stored_named_record;;
open Source_named_container_retained;;
open Source_stored_lfp_state;;
open Source_stored_lfp_domain_state;;
open Source_stored_lfp_shape;;
open Source_stored_lfp_data;;
open Source_resolution_block_growth;;
open Source_resolution_lookup_growth;;
open Source_declaration_checks;;
let SOURCE_PASS_OUTSIDE_POSITIVE_PRIOR_MEMBER = prove
 (`!blocks r fe p isRec q major.
   source_lfpContainerCover(source_flattenEnv fe)blocks /\
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major /\
   source_classPositiveContainer(source_flattenEnv(source_passEnv q))major /\ source_majorMember major=NONE ==>
   ?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME(source_majorInd major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_CTOR_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `formerEnv:kenv` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_lfpPriorContainerCover(source_flattenEnv fe)
    (source_flattenEnv(source_passEnv q))blocks` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_FORMERS_CONTAINER_COVER THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;
      `source_passFormers q`;`source_passShape q`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `source_classPositiveContainer(source_flattenEnv(source_passEnv q))major` THEN
  ASM_REWRITE_TAC[SOURCE_CLASS_POSITIVE_CONTAINER] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_resolved(source_flattenEnv fe)(source_majorInd major)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`SourceNestCtx [] [] 0 [] [] LZero(Env_find(source_flattenEnv(source_passEnv q)))`;
      `source_majorInd major`;`source_majorNumParams major`;`source_majorCtors major`]
      SOURCE_NEST_CONTAINER_FORMER_LOOKUP) THEN
    ASM_REWRITE_TAC[SOURCE_CTXFIND;GSYM SOURCE_TARGET_CTORS_OF] THEN
    DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THEN
    SUBGOAL_THEN `source_findIndex(source_majorInd major)(source_memberNames(source_passShape q))=NONE` ASSUME_TAC THENL
     [UNDISCH_TAC `source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major` THEN
      ASM_REWRITE_TAC[SOURCE_MAJOR_CTOR_SOURCE] THEN MESON_TAC[];ALL_TAC] THEN
    MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
      `source_majorInd major`]SOURCE_PASS_OUTSIDE_FORMER_LOOKUP) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SOURCE_RESOLVED] THEN ASM_MESON_TAC[distinctness "option"];ALL_TAC] THEN
  MP_TAC(SPECL[`source_majorInd major`;`source_majorNumParams major`;`source_majorCtors major`]
    (REWRITE_RULE[SOURCE_LFP_PRIOR_CONTAINER_COVER]
      (ASSUME `source_lfpPriorContainerCover(source_flattenEnv fe)(source_flattenEnv(source_passEnv q))blocks`))) THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_PASS_OUTSIDE_POSITIVE_CONTAINER_EQUAL = prove
 (`!S priorval blocks r fe p isRec q major np.
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval blocks /\ source_lfpShapeCoverage blocks /\
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major /\
   source_classPositiveContainer(source_flattenEnv(source_passEnv q))major /\ source_majorMember major=NONE ==>
   source_targetCtorsOf(source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)))(source_majorInd major)=
    source_targetCtorsOf(source_flattenEnv(source_passEnv q))(source_majorInd major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpContainerCover(source_flattenEnv fe)blocks` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_SCOPE_CONTAINER_COVER THEN
    ASM_MESON_TAC[SOURCE_LFP_CONTAINER_READING_STATE;SOURCE_LFP_CONTAINER_FORMER_STATE];ALL_TAC] THEN
  SUBGOAL_THEN `?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME(source_majorInd major)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PASS_OUTSIDE_POSITIVE_PRIOR_MEMBER THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `source_classPositiveContainer(source_flattenEnv(source_passEnv q))major` THEN
  ASM_REWRITE_TAC[SOURCE_CLASS_POSITIVE_CONTAINER] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`SourceNestCtx [] [] 0 [] [] LZero(Env_find(source_flattenEnv(source_passEnv q)))`;
    `source_majorInd major`;`source_majorNumParams major`;`source_majorCtors major`]SOURCE_NEST_CONTAINER_FORMER_LOOKUP) THEN
  ASM_REWRITE_TAC[SOURCE_CTXFIND;GSYM SOURCE_TARGET_CTORS_OF] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_findIndex(source_majorInd major)(source_memberNames(source_passShape q))=NONE` ASSUME_TAC THENL
   [UNDISCH_TAC `source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major` THEN
    ASM_REWRITE_TAC[SOURCE_MAJOR_CTOR_SOURCE] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find(source_flattenEnv fe)(source_majorInd major)=SOME(CIIndAll cv caps)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_PASS_OUTSIDE_FORMER_LOOKUP];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`source_flattenEnv fe`;`priorval:kname->(kname->num)->V`;
    `blocks:source_lfp_datum list`;`source_majorInd major`;`cv:constant_val`;`caps:ind_caps`]
    SOURCE_STORED_NAMED_DATUM_FORMER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_CONTAINER_READING_STATE;SOURCE_LFP_CONTAINER_FORMER_STATE];
    REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC] THEN
  ABBREV_TAC `D=source_storedDatum blocks(source_majorInd major)` THEN
  ABBREV_TAC `m=source_lfpMember D(source_majorInd major)` THEN
  SUBGOAL_THEN `source_lfpTableShape D /\ source_lfpConstructorDomains S D(source_flattenEnv fe) /\
    m<source_lfpMembers D` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_SHAPE_COVERAGE;SOURCE_LFP_CONTAINER_READING_STATE;
      SOURCE_LFP_CONSTRUCTOR_COVERAGE;SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  SUBGOAL_THEN `source_lookupGrowth(source_flattenEnv fe)(source_flattenEnv(source_passEnv q)) /\
    source_lookupGrowth(source_flattenEnv fe)(source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)))`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_BLOCK_PASS_LOOKUP_GROWTH];ALL_TAC] THEN
    MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_TRANS THEN EXISTS_TAC `source_flattenEnv(source_passEnv q)` THEN
    ASM_MESON_TAC[SOURCE_BLOCK_PASS_LOOKUP_GROWTH;SOURCE_PASS_CTOR_LOOKUP_GROWTH];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`source_flattenEnv fe`;`source_flattenEnv(source_passEnv q)`;
    `m:num`;`source_majorInd major`;`cv:constant_val`;`caps:ind_caps`]SOURCE_NAMED_CONTAINER_PRESENT_GROWTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`source_flattenEnv fe`;
    `source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q))`;
    `m:num`;`source_majorInd major`;`cv:constant_val`;`caps:ind_caps`]SOURCE_NAMED_CONTAINER_PRESENT_GROWTH) THEN
  ASM_REWRITE_TAC[]);;
let source_pass_positive_container_theorems=[
 "SOURCE_PASS_OUTSIDE_POSITIVE_PRIOR_MEMBER",SOURCE_PASS_OUTSIDE_POSITIVE_PRIOR_MEMBER;
 "SOURCE_PASS_OUTSIDE_POSITIVE_CONTAINER_EQUAL",SOURCE_PASS_OUTSIDE_POSITIVE_CONTAINER_EQUAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PASS POSITIVE CONTAINER VERIFIED] %s\n%!" name)source_pass_positive_container_theorems;;
