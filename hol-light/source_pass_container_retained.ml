(* Outside class containers are prior records. Transport their exact
   constructor list through the temporary former and constructor stores
   without requiring a current-block core in the normalization state. *)
open Con_leche;;
open Source_container_retained;;
open Source_major_ctor_source;;
open Source_resolution_block_growth;;
open Source_group_replacement;;
open Source_eta_names_block;;
let SOURCE_PASS_OUTSIDE_FORMER_LOOKUP = prove
 (`!r fe p isRec q name. source_checkBlockPass r fe p isRec=INR q /\
   source_findIndex name(source_memberNames(source_passShape q))=NONE ==>
   Env_find(source_flattenEnv(source_passEnv q))name=Env_find(source_flattenEnv fe)name`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_CTOR_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `env:kenv` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~MEM name(MAP cv_name(source_passFormers q))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_NAMES;SOURCE_FIND_INDEX_PRESENT;distinctness "option"];ALL_TAC] THEN
  SUBGOAL_THEN `env=source_consBlockInds(source_passShape q)isRec(source_passFormers q)0(source_flattenEnv fe)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN];ASM_SIMP_TAC[SOURCE_FORMERS_LOOKUP_OTHER]]);;
let SOURCE_PASS_CTOR_LOOKUP_GROWTH = prove
 (`!r fe p isRec q np. source_checkBlockPass r fe p isRec=INR q ==>
   source_lookupGrowth(source_flattenEnv(source_passEnv q))
    (source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_BLOCK_CTORS_LOOKUP_GROWTH THEN
  REWRITE_TAC[SOURCE_LOOKUP_GROWTH] THEN
  ASM_MESON_TAC[SOURCE_BLOCK_PASS_CTOR_FRESH]);;
let SOURCE_PASS_OUTSIDE_CTORS_RETAINED = prove
 (`!S cval blocks r fe p isRec q major np.
   source_lfpReadingState S(source_flattenEnv fe)cval blocks /\ source_lfpShapeCoverage blocks /\
   source_checkBlockPass r fe p isRec=INR q /\
   source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major /\
   source_majorMember major=NONE ==>
   ?actual. source_targetCtorsOf(source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)))
    (source_majorInd major)=SOME(actual,source_majorCtors major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major` THEN
  ASM_REWRITE_TAC[SOURCE_MAJOR_CTOR_SOURCE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_TAC `actual:num`)) THEN
  SUBGOAL_THEN `?former caps. Env_find(source_flattenEnv(source_passEnv q))(source_majorInd major)=SOME(CIIndAll former caps)`
    (X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THENL
   [MP_TAC(SPECL[`SourceNestCtx [] [] 0 [] [] LZero(Env_find(source_flattenEnv(source_passEnv q)))`;
     `source_majorInd major`;`actual:num`;`source_majorCtors major`]SOURCE_NEST_CONTAINER_FORMER_LOOKUP) THEN
    ASM_REWRITE_TAC[SOURCE_CTXFIND;GSYM SOURCE_TARGET_CTORS_OF];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find(source_flattenEnv fe)(source_majorInd major)=SOME(CIIndAll former caps)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_PASS_OUTSIDE_FORMER_LOOKUP];ALL_TAC] THEN
  SUBGOAL_THEN `source_lookupGrowth(source_flattenEnv fe)(source_flattenEnv(source_passEnv q)) /\
    source_lookupGrowth(source_flattenEnv fe)(source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)))`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_BLOCK_PASS_LOOKUP_GROWTH];ALL_TAC] THEN
    MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_TRANS THEN EXISTS_TAC `source_flattenEnv(source_passEnv q)` THEN
    ASM_MESON_TAC[SOURCE_BLOCK_PASS_LOOKUP_GROWTH;SOURCE_PASS_CTOR_LOOKUP_GROWTH];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`source_flattenEnv fe`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
    `source_flattenEnv(source_passEnv q)`;`source_majorInd major`;`former:constant_val`;`caps:ind_caps`]
    SOURCE_STORED_CONTAINER_PRESENT_GROWTH) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`source_flattenEnv fe`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
    `source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q))`;
    `source_majorInd major`;`former:constant_val`;`caps:ind_caps`]
    SOURCE_STORED_CONTAINER_PRESENT_GROWTH) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_pass_container_retained_theorems=[
 "SOURCE_PASS_OUTSIDE_FORMER_LOOKUP",SOURCE_PASS_OUTSIDE_FORMER_LOOKUP;
 "SOURCE_PASS_CTOR_LOOKUP_GROWTH",SOURCE_PASS_CTOR_LOOKUP_GROWTH;
 "SOURCE_PASS_OUTSIDE_CTORS_RETAINED",SOURCE_PASS_OUTSIDE_CTORS_RETAINED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PASS CONTAINER RETAINED VERIFIED] %s\n%!" name)source_pass_container_retained_theorems;;
