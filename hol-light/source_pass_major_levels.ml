(* Accepted own signatures and concrete outside inference pins determine
   the exact universe-vector arity at the installed class former. *)
open Con_leche;;
open Source_core_named_arity;;
open Source_major_pin_run;;
open Source_major_arity_run;;
open Source_pass_former_caps;;
open Source_pass_container_retained;;
let SOURCE_PASS_OWN_FORMER_LEVELS = prove
 (`!r fe p isRec q np i name cv caps.
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_nthOption(source_memberNames(source_passShape q))i=SOME name /\
   Env_find(source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)))name=SOME(CIIndAll cv caps) ==>
   cv_lparams cv=source_blockLps(source_passShape q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_CTOR_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `out:kenv` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`r:source_calls`;`source_flattenEnv fe`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
    `source_passFormers q`;`source_passShape q`;`i:num`;`name:kname`]SOURCE_ACCEPTED_FORMER_NAME_CAPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `former:constant_val` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `Env_find(source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)))name=
    SOME(CIIndAll former(source_blockCapsAt(source_passShape q)i isRec))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_PASS_CTOR_LOOKUP_GROWTH;SOURCE_LOOKUP_GROWTH];ALL_TAC] THEN
  SUBGOAL_THEN `former:constant_val=cv` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[injectivity "option";injectivity "constant_info"];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(cv:constant_val)(source_passFormers q)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  SUBGOAL_THEN `cv_lparams cv=source_blockLps p` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_LEVELS];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN;SOURCE_BLOCK_SORT_LEVELS]);;
let SOURCE_PASS_MAJOR_LEVEL_COUNT = prove
 (`!mode fe p isRec q np major cv caps.
   source_checkBlockPass(source_core mode)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major /\
   source_majorArityRun(source_flattenEnv(source_passEnv q))(source_passShape q)major /\
   source_majorPinRun(source_core mode)(source_flattenEnv(source_passEnv q))(source_bs_nP(source_passShape q))major /\
   Env_find(source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)))(source_majorInd major)=
    SOME(CIIndAll cv caps) ==>
   LENGTH(source_majorLevels major)=LENGTH(cv_lparams cv)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `source_majorMember major`(cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `i:num` ASSUME_TAC)) THENL
   [UNDISCH_TAC `source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major` THEN
    ASM_REWRITE_TAC[SOURCE_MAJOR_CTOR_SOURCE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_TAC `actual:num`)) THEN
    MP_TAC(SPECL[`SourceNestCtx [] [] 0 [] [] LZero(Env_find(source_flattenEnv(source_passEnv q)))`;
      `source_majorInd major`;`actual:num`;`source_majorCtors major`]SOURCE_NEST_CONTAINER_FORMER_LOOKUP) THEN
    ASM_REWRITE_TAC[SOURCE_CTXFIND;GSYM SOURCE_TARGET_CTORS_OF] THEN
    DISCH_THEN(X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `cps:ind_caps` ASSUME_TAC)) THEN
    SUBGOAL_THEN `Env_find(source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)))(source_majorInd major)=
      SOME(CIIndAll former cps)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_PASS_CTOR_LOOKUP_GROWTH;SOURCE_LOOKUP_GROWTH];ALL_TAC] THEN
    SUBGOAL_THEN `former:constant_val=cv /\ cps:ind_caps=caps` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
     [ASM_MESON_TAC[injectivity "option";injectivity "constant_info"];ALL_TAC] THEN
    UNDISCH_TAC `source_majorPinRun(source_core mode)(source_flattenEnv(source_passEnv q))(source_bs_nP(source_passShape q))major` THEN
    REWRITE_TAC[SOURCE_MAJOR_PIN_RUN] THEN DISCH_THEN(X_CHOOSE_TAC `out:bool`) THEN
    MATCH_MP_TAC SOURCE_CORE_OUTSIDE_PIN_ARITY THEN
    MAP_EVERY EXISTS_TAC[`mode:source_mode`;`source_flattenEnv(source_passEnv q)`;`source_bs_nP(source_passShape q)`;
      `out:bool`;`caps:ind_caps`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_memberNames(source_passShape q))i=SOME(source_majorInd major)` ASSUME_TAC THENL
   [UNDISCH_TAC `source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major` THEN
    ASM_REWRITE_TAC[SOURCE_MAJOR_CTOR_SOURCE] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `cv_lparams cv=source_blockLps(source_passShape q)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PASS_OWN_FORMER_LEVELS THEN
    MAP_EVERY EXISTS_TAC[`source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`np:num`;
      `i:num`;`source_majorInd major`;`caps:ind_caps`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `source_majorArityRun(source_flattenEnv(source_passEnv q))(source_passShape q)major` THEN
  ASM_REWRITE_TAC[SOURCE_MAJOR_ARITY_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH_MAP]);;
let source_pass_major_levels_theorems=[
 "SOURCE_PASS_OWN_FORMER_LEVELS",SOURCE_PASS_OWN_FORMER_LEVELS;
 "SOURCE_PASS_MAJOR_LEVEL_COUNT",SOURCE_PASS_MAJOR_LEVEL_COUNT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PASS MAJOR LEVELS VERIFIED] %s\n%!" name)source_pass_major_levels_theorems;;
