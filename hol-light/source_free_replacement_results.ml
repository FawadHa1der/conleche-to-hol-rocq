(* Return arguments are transported under actual simultaneous replacement.
   The explicit head condition rules out adding arguments at the result head. *)
open Con_leche;;
open Source_free_replacement_spine;;
open Source_raw_result_values;;
open Source_ordinary_result_bounds;;
open Source_result_parameter_indices;;
open Source_canonical_index_values;;
let SOURCE_FREE_REPLACEMENT_APP_ARGS = prove
 (`!e f. getAppArgs(source_replaceFVars f(getAppFn e))=[] ==>
   getAppArgs(source_replaceFVars f e)=MAP(source_replaceFVars f)(getAppArgs e)`,
  MATCH_MP_TAC expr_INDUCT THEN
  REWRITE_TAC[getAppFn;getAppArgs;SOURCE_REPLACE_FVARS;MAP;MAP_APPEND] THEN MESON_TAC[]);;
let SOURCE_FREE_REPLACEMENT_RESULT_VALUES = prove
 (`!body S cval env phi f ds dt rho target xs.
   source_fvarRange body<=ds /\ source_bvarBound body<=LENGTH xs /\
   source_freeImages S cval env phi f ds dt rho target /\
   getAppArgs(source_replaceFVars f(getAppFn body))=[] ==>
   MAP(\a. interp S cval env(source_closeN dt(LENGTH xs)a)phi(source_consValues xs target))
     (getAppArgs(source_replaceFVars f body))=
   MAP(\a. interp S cval env(source_closeN ds(LENGTH xs)a)phi(source_consValues xs rho))(getAppArgs body)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_FREE_REPLACEMENT_APP_ARGS;GSYM MAP_o;o_DEF] THEN
  MATCH_MP_TAC MAP_EQ THEN BETA_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_FREE_REPLACEMENT_READING THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`body:kexpr`;`ds:num`]SOURCE_APP_ARGS_RANGE) THEN
  MP_TAC(SPECL[`body:kexpr`;`LENGTH(xs:V list)`]SOURCE_APP_ARGS_BVAR_BOUND) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM]);;
let SOURCE_FREE_REPLACEMENT_CTOR_RESULTS = prove
 (`!e nf fs body S cval env phi f ds dt rho target xs.
   source_stripPis nf e=SOME(fs,body) /\ source_fvarRange e<=ds /\ source_bvarBound e=0 /\
   source_freeImages S cval env phi f ds dt rho target /\ LENGTH(xs:V list)=nf /\
   getAppArgs(source_replaceFVars f(getAppFn body))=[] ==>
   MAP(\a. interp S cval env a phi(source_consValues xs target))
     (source_readCtorResults dt nf(source_replaceFVars f e))=
   MAP(\a. interp S cval env a phi(source_consValues xs rho))(source_readCtorResults ds nf e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_mkPis fs body=e /\ LENGTH(fs:kexpr list)=nf` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_STRIP_PIS_REBUILD];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange body<=ds /\ source_bvarBound body<=LENGTH(xs:V list)`
    STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`fs:kexpr list`;`body:kexpr`;`ds:num`;`0`]SOURCE_MK_PIS_RESULT_BOUNDS) THEN
    ASM_REWRITE_TAC[LE_REFL;ADD_CLAUSES];ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM(ASSUME `source_mkPis fs body=e`);GSYM(ASSUME `LENGTH(fs:kexpr list)=nf`)] THEN
  REWRITE_TAC[SOURCE_REPLACE_FVARS_MK_PIS;SOURCE_READ_CTOR_RESULT_MK_PIS] THEN
  SUBGOAL_THEN `LENGTH(fs:kexpr list)=LENGTH(MAP(source_replaceFVars f)fs)` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_MAP];ALL_TAC] THEN
  ONCE_REWRITE_TAC[ASSUME `LENGTH(fs:kexpr list)=LENGTH(MAP(source_replaceFVars f)fs)`] THEN
  REWRITE_TAC[SOURCE_READ_CTOR_RESULT_MK_PIS;LENGTH_MAP;GSYM MAP_o;o_DEF] THEN
  SUBGOAL_THEN `LENGTH(fs:kexpr list)=LENGTH(xs:V list)` SUBST1_TAC THENL
   [ASM_MESON_TAC[];MATCH_MP_TAC SOURCE_FREE_REPLACEMENT_RESULT_VALUES THEN ASM_REWRITE_TAC[]]);;
let source_free_replacement_results_theorems=[
 "SOURCE_FREE_REPLACEMENT_APP_ARGS",SOURCE_FREE_REPLACEMENT_APP_ARGS;
 "SOURCE_FREE_REPLACEMENT_RESULT_VALUES",SOURCE_FREE_REPLACEMENT_RESULT_VALUES;
 "SOURCE_FREE_REPLACEMENT_CTOR_RESULTS",SOURCE_FREE_REPLACEMENT_CTOR_RESULTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FREE REPLACEMENT RESULTS VERIFIED] %s\n%!" name)source_free_replacement_results_theorems;;
