(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_core_named_arity;;
open Source_anyfuel_prefix;;
open Source_group_former_lookup;;
open Source_major_arity_run;;
open Source_major_ctor_source;;
open Source_major_pin_run;;
open Source_nat_growth;;
open Source_nest_records;;
open Source_pass_container_retained;;
open Source_pass_former_caps;;
open Source_pass_major_levels;;
open Source_target_major;;

let SOURCE_ANYFUEL_PASS_MAJOR_LEVEL_COUNT = prove
 (`!mode anyFuel fe p isRec q np major cv caps.
   source_checkBlockPass(source_pureKnot mode anyFuel)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major /\
   source_majorArityRun(source_flattenEnv(source_passEnv q))(source_passShape q)major /\
   source_majorPinRun(source_pureKnot mode anyFuel)(source_flattenEnv(source_passEnv q))(source_bs_nP(source_passShape q))major /\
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
    UNDISCH_TAC `source_majorPinRun(source_pureKnot mode anyFuel)(source_flattenEnv(source_passEnv q))(source_bs_nP(source_passShape q))major` THEN
    REWRITE_TAC[SOURCE_MAJOR_PIN_RUN] THEN DISCH_THEN(X_CHOOSE_TAC `out:bool`) THEN
    MATCH_MP_TAC SOURCE_ANYFUEL_CORE_OUTSIDE_PIN_ARITY THEN
    MAP_EVERY EXISTS_TAC[`mode:source_mode`;`anyFuel:num`;`source_flattenEnv(source_passEnv q)`;`source_bs_nP(source_passShape q)`;
      `out:bool`;`caps:ind_caps`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_memberNames(source_passShape q))i=SOME(source_majorInd major)` ASSUME_TAC THENL
   [UNDISCH_TAC `source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major` THEN
    ASM_REWRITE_TAC[SOURCE_MAJOR_CTOR_SOURCE] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `cv_lparams cv=source_blockLps(source_passShape q)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PASS_OWN_FORMER_LEVELS THEN
    MAP_EVERY EXISTS_TAC[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`np:num`;
      `i:num`;`source_majorInd major`;`caps:ind_caps`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `source_majorArityRun(source_flattenEnv(source_passEnv q))(source_passShape q)major` THEN
  ASM_REWRITE_TAC[SOURCE_MAJOR_ARITY_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH_MAP]);;
let source_anyfuel_pass_major_levels_theorems=[
 "SOURCE_ANYFUEL_PASS_MAJOR_LEVEL_COUNT",SOURCE_ANYFUEL_PASS_MAJOR_LEVEL_COUNT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_pass_major_levels_theorems;;
