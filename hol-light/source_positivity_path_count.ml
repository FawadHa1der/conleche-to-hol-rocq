(* The actual restored path and K53 telescope consume the same number of
   binders; annotation erasure and fresh source opening preserve that count. *)
open Con_leche;;
open Source_positivity_path_opening;;
open Source_variable_telescope;;
open Source_ih_index_count;;
open Source_opened_placeholders;;
open Source_canonical_erasure;;
let SOURCE_ERASE_PI_COUNT = prove
 (`!e. LENGTH(FST(source_piBinders(source_eraseFVarTys e)))=LENGTH(FST(source_piBinders e))`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_PI_BINDERS;FST;LENGTH] THEN
  REWRITE_TAC[GSYM SOURCE_ERASE_FVAR_TYS] THEN MESON_TAC[]);;
let SOURCE_MK_PIS_PI_COUNT = prove
 (`!ds body. LENGTH(FST(source_piBinders(source_mkPis ds body)))=LENGTH ds+LENGTH(FST(source_piBinders body))`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_MK_PIS;SOURCE_PI_BINDERS;FST;LENGTH;ADD_CLAUSES]);;
let SOURCE_OPEN_PHS_VARIABLES = prove
 (`!k d. ALL(\a. ?i ty. a=EFVar i ty)(source_openPhs k d)`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_OPEN_PHS;ALL] THEN MESON_TAC[]);;
let SOURCE_POS_NAMED_PATH_COUNT = prove
 (`!ctx prog d nf leafDepth leaf f dt n us.
   source_posScopedPath ctx prog d nf leafDepth leaf /\
   (!i h. f i=SOME h ==> source_bvarBound h=0) /\
   (!i. f(d+i)=SOME(EFVar(dt+i)(ESort LZero))) /\
   getAppFn(source_replaceFVars f leaf)=EConst n us ==>
   leafDepth=d+LENGTH(FST(source_piBinders(source_replaceFVars f nf)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`d:num`;`nf:kexpr`;`leafDepth:num`;`leaf:kexpr`]
    SOURCE_POS_SCOPED_PATH_OPENING) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL[`f:num->kexpr option`;`dt:num`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num`(X_CHOOSE_THEN `ds:kexpr list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `LENGTH(FST(source_piBinders(source_replaceFVars f leaf)))=0` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NAMED_PI_COUNT_ZERO THEN MAP_EVERY EXISTS_TAC[`n:kname`;`us:klevel list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`source_openPhs k dt`;`source_replaceFVars f nf`;`source_replaceFVars f leaf`]SOURCE_VARIABLE_INST_PIS_COUNT) THEN
  ASM_REWRITE_TAC[SOURCE_OPEN_PHS_VARIABLES;SOURCE_OPEN_PHS_LENGTH;ADD_CLAUSES] THEN MESON_TAC[]);;
let SOURCE_POS_K53_PATH_COUNT = prove
 (`!ctx prog d nf leafDepth leaf f dt n us field tele tail m vs.
   source_posScopedPath ctx prog d nf leafDepth leaf /\
   (!i h. f i=SOME h ==> source_bvarBound h=0) /\
   (!i. f(d+i)=SOME(EFVar(dt+i)(ESort LZero))) /\
   getAppFn(source_replaceFVars f leaf)=EConst n us /\
   source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars f nf) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_mkPis tele tail) /\ getAppFn tail=EConst m vs ==>
   leafDepth=d+LENGTH tele`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(FST(source_piBinders(source_replaceFVars f nf)))=LENGTH(tele:kexpr list)` ASSUME_TAC THENL
   [SUBGOAL_THEN `LENGTH(FST(source_piBinders tail))=0` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_NAMED_PI_COUNT_ZERO THEN MAP_EVERY EXISTS_TAC[`m:kname`;`vs:klevel list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MP_TAC(AP_TERM `\e:kexpr. LENGTH(FST(source_piBinders e))`
      (TRANS(SYM(ASSUME `source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars f nf)`))
       (ASSUME `source_eraseFVarTys field=source_eraseFVarTys(source_mkPis tele tail)`))) THEN
    ASM_REWRITE_TAC[SOURCE_ERASE_PI_COUNT;SOURCE_MK_PIS_PI_COUNT;ADD_CLAUSES];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`d:num`;`nf:kexpr`;`leafDepth:num`;`leaf:kexpr`;
    `f:num->kexpr option`;`dt:num`;`n:kname`;`us:klevel list`]SOURCE_POS_NAMED_PATH_COUNT) THEN ASM_REWRITE_TAC[]);;
let source_positivity_path_count_theorems=[
 "SOURCE_ERASE_PI_COUNT",SOURCE_ERASE_PI_COUNT;
 "SOURCE_MK_PIS_PI_COUNT",SOURCE_MK_PIS_PI_COUNT;
 "SOURCE_OPEN_PHS_VARIABLES",SOURCE_OPEN_PHS_VARIABLES;
 "SOURCE_POS_NAMED_PATH_COUNT",SOURCE_POS_NAMED_PATH_COUNT;
 "SOURCE_POS_K53_PATH_COUNT",SOURCE_POS_K53_PATH_COUNT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY PATH COUNT VERIFIED] %s\n%!" name)source_positivity_path_count_theorems;;
