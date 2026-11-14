(* Exact universe instantiation commutes with original constructor telescope
   operations, including source substitution with unchanged annotations. *)
open Con_leche;;
open Source_syntax;;
open Source_nest_syntax;;
let SOURCE_LEVELS_INST1 = prove
 (`!e ks us v k. source_instantiateLevels ks us(source_inst1 v k e)=
   source_inst1(source_instantiateLevels ks us v)k(source_instantiateLevels ks us e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_INSTANTIATELEVELS;SOURCE_INST1] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_INSTANTIATELEVELS]) THEN ASM_MESON_TAC[]);;
let SOURCE_LEVELS_MK_PIS = prove
 (`!ds ks us body. source_instantiateLevels ks us(source_mkPis ds body)=
   source_mkPis(MAP(source_instantiateLevels ks us)ds)(source_instantiateLevels ks us body)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_MK_PIS;SOURCE_INSTANTIATELEVELS;MAP]);;
let SOURCE_LEVELS_STRIP_PIS = prove
 (`!n e ds body ks us. source_stripPis n e=SOME(ds,body) ==>
   source_stripPis n(source_instantiateLevels ks us e)=
    SOME(MAP(source_instantiateLevels ks us)ds,source_instantiateLevels ks us body)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`n:num`;`e:kexpr`;`ds:kexpr list`;`body:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM)(SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[SOURCE_LEVELS_MK_PIS] THEN
  MP_TAC(SPECL[`MAP(source_instantiateLevels ks us)ds`;`source_instantiateLevels ks us body`]SOURCE_STRIP_MK_PIS) THEN
  REWRITE_TAC[LENGTH_MAP]);;
let SOURCE_LEVELS_INST_PIS = prove
 (`!args e tail ks us. source_instPisWith args e=SOME tail ==>
   source_instPisWith(MAP(source_instantiateLevels ks us)args)(source_instantiateLevels ks us e)=
    SOME(source_instantiateLevels ks us tail)`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INST_PIS_WITH;MAP;injectivity "option"] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_INST_PIS_WITH;distinctness "option";SOURCE_INSTANTIATELEVELS;MAP;GSYM SOURCE_LEVELS_INST1] THEN
  ASM_MESON_TAC[]);;
let SOURCE_LEVELS_APP_PARTS = prove
 (`!e ks us. getAppFn(source_instantiateLevels ks us e)=source_instantiateLevels ks us(getAppFn e) /\
   getAppArgs(source_instantiateLevels ks us e)=MAP(source_instantiateLevels ks us)(getAppArgs e)`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_INSTANTIATELEVELS;getAppFn;getAppArgs;MAP;MAP_APPEND] THEN MESON_TAC[]);;
let source_universe_telescope_theorems=[
 "SOURCE_LEVELS_INST1",SOURCE_LEVELS_INST1;
 "SOURCE_LEVELS_MK_PIS",SOURCE_LEVELS_MK_PIS;
 "SOURCE_LEVELS_STRIP_PIS",SOURCE_LEVELS_STRIP_PIS;
 "SOURCE_LEVELS_INST_PIS",SOURCE_LEVELS_INST_PIS;
 "SOURCE_LEVELS_APP_PARTS",SOURCE_LEVELS_APP_PARTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE UNIVERSE TELESCOPE VERIFIED] %s\n%!" name)source_universe_telescope_theorems;;
