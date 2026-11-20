(* Universe reinstantiation preserves the actual return argument readings,
   separately from the already checked constructor field telescope. *)
open Con_leche;;
open Source_ctor_field_levels;;
open Source_parameters;;
open Source_canonical_index_values;;
open Source_crest_level_parameters;;
open Source_universe_telescope;;
let SOURCE_APP_ARGS_EXPR_PARAMS = prove
 (`!e ks. source_exprParams ks e ==> ALL(source_exprParams ks)(getAppArgs e)`,
  MATCH_MP_TAC expr_INDUCT THEN
  REWRITE_TAC[SOURCE_EXPR_PARAMS;getAppArgs;ALL;ALL_APPEND] THEN MESON_TAC[]);;
let SOURCE_CTOR_RESULTS_EXPR_PARAMS = prove
 (`!e nf fs body ks d. source_stripPis nf e=SOME(fs,body) /\ source_exprParams ks e ==>
   ALL(source_exprParams ks)(source_readCtorResults d nf e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`nf:num`;`e:kexpr`;`fs:kexpr list`;`body:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM(ASSUME `source_mkPis fs body=e`);GSYM(ASSUME `LENGTH(fs:kexpr list)=nf`)] THEN
  REWRITE_TAC[SOURCE_READ_CTOR_RESULT_MK_PIS;ALL_MAP;o_DEF] THEN
  SUBGOAL_THEN `source_exprParams ks body` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTOR_TELESCOPE_PARAMS];ALL_TAC] THEN
  MP_TAC(SPECL[`body:kexpr`;`ks:kname list`]SOURCE_APP_ARGS_EXPR_PARAMS) THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[SOURCE_CLOSE_EXPR_PARAMS]);;
let SOURCE_LEVELS_READ_CTOR_RESULTS = prove
 (`!e nf fs body ks us d. source_stripPis nf e=SOME(fs,body) ==>
   source_readCtorResults d nf(source_instantiateLevels ks us e)=
    MAP(source_instantiateLevels ks us)(source_readCtorResults d nf e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`nf:num`;`e:kexpr`;`fs:kexpr list`;`body:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM(ASSUME `source_mkPis fs body=e`);GSYM(ASSUME `LENGTH(fs:kexpr list)=nf`)] THEN
  REWRITE_TAC[SOURCE_LEVELS_MK_PIS;SOURCE_READ_CTOR_RESULT_MK_PIS] THEN
  SUBGOAL_THEN `LENGTH(fs:kexpr list)=LENGTH(MAP(source_instantiateLevels ks us)fs)` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_MAP];ALL_TAC] THEN
  ONCE_REWRITE_TAC[ASSUME `LENGTH(fs:kexpr list)=LENGTH(MAP(source_instantiateLevels ks us)fs)`] THEN
  REWRITE_TAC[SOURCE_READ_CTOR_RESULT_MK_PIS;LENGTH_MAP;SOURCE_LEVELS_APP_PARTS;
    GSYM MAP_o;o_DEF;SOURCE_LEVELS_CLOSE]);;
let SOURCE_CTOR_RESULT_VALUES_LEVELS = prove
 (`!e nf fs body ks us d S cval env phi rho.
   source_stripPis nf e=SOME(fs,body) /\ source_exprParams ks e /\ LENGTH ks=LENGTH us ==>
   MAP(\a. interp S cval env a phi rho)(source_readCtorResults d nf(source_instantiateLevels ks us e))=
   MAP(\a. interp S cval env a(Level_substFn phi ks us)rho)(source_readCtorResults d nf e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`e:kexpr`;`nf:num`;`fs:kexpr list`;`body:kexpr`;`ks:kname list`;`us:klevel list`;`d:num`]
    SOURCE_LEVELS_READ_CTOR_RESULTS) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM MAP_o;o_DEF] THEN MATCH_MP_TAC MAP_EQ THEN BETA_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_INTERP_LEVELS THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`e:kexpr`;`nf:num`;`fs:kexpr list`;`body:kexpr`;`ks:kname list`;`d:num`]
    SOURCE_CTOR_RESULTS_EXPR_PARAMS) THEN ASM_REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;
let source_ctor_result_levels_theorems=[
 "SOURCE_APP_ARGS_EXPR_PARAMS",SOURCE_APP_ARGS_EXPR_PARAMS;
 "SOURCE_CTOR_RESULTS_EXPR_PARAMS",SOURCE_CTOR_RESULTS_EXPR_PARAMS;
 "SOURCE_LEVELS_READ_CTOR_RESULTS",SOURCE_LEVELS_READ_CTOR_RESULTS;
 "SOURCE_CTOR_RESULT_VALUES_LEVELS",SOURCE_CTOR_RESULT_VALUES_LEVELS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CTOR RESULT LEVELS VERIFIED] %s\n%!" name)source_ctor_result_levels_theorems;;
