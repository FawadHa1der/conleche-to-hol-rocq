(* Named leaf restoration preserves the application count; hole restoration
   supplies the saved parameters, and stored former syntax supplies arity. *)
open Con_leche;;
open Source_hole_restored_arity;;
open Source_telescope_return_prefix;;
open Source_container_arity_run;;
let SOURCE_RESTORED_NAMED_LEAF = prove
 (`!e f n us. getAppFn e=EConst n us ==>
   getAppFn(source_replaceFVars f e)=EConst n us /\
   LENGTH(getAppArgs(source_replaceFVars f e))=LENGTH(getAppArgs e) /\
   source_piResult(source_replaceFVars f e)=source_replaceFVars f e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_replaceFVars f e=mkAppN(EConst n us)(MAP(source_replaceFVars f)(getAppArgs e))`
    ASSUME_TAC THENL
   [GEN_REWRITE_TAC(LAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN
    ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS_MKAPPN;SOURCE_REPLACE_FVARS];ALL_TAC] THEN
  SUBGOAL_THEN `getAppFn(source_replaceFVars f e)=EConst n us` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_MKAPPN_HEAD;getAppFn];ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[];CONJ_TAC] THENL
   [ASM_REWRITE_TAC[SOURCE_MKAPPN_ARGS;getAppArgs;APPEND;LENGTH_MAP];
    MATCH_MP_TAC SOURCE_PI_RESULT_NONPI THEN ASM_MESON_TAC[getAppFn;distinctness "kexpr"]]);;
let SOURCE_RESTORED_HOLE_PI_ARITY = prove
 (`!ctx prog e i ty h.
   source_nestHoleAt ctx prog i=SOME h /\ getAppFn e=EFVar i ty /\
   LENGTH(getAppArgs e)+LENGTH(source_keyArgs(source_holeKey h))=source_nestArity ctx(source_keyName(source_holeKey h)) ==>
   getAppFn(source_piResult(source_replaceFVars(source_nestHoleImg ctx prog)e))=
     EConst(source_keyName(source_holeKey h))(source_keyLevels(source_holeKey h)) /\
   LENGTH(getAppArgs(source_piResult(source_replaceFVars(source_nestHoleImg ctx prog)e)))=
     source_nestArity ctx(source_keyName(source_holeKey h))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`e:kexpr`;`i:num`;`ty:kexpr`;`h:source_nest_hole`]
    SOURCE_RESTORED_HOLE_ARITY) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_piResult(source_replaceFVars(source_nestHoleImg ctx prog)e)=
    source_replaceFVars(source_nestHoleImg ctx prog)e` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_PI_RESULT_NONPI THEN ASM_MESON_TAC[getAppFn;distinctness "kexpr"];ASM_REWRITE_TAC[]]);;
let SOURCE_STORED_NEST_ARITY = prove
 (`!ctx env n cv caps ps fs s.
   source_ctxFind ctx=Env_find env /\ Env_find env n=SOME(CIIndAll cv caps) /\
   cv_type cv=source_mkPis ps(source_mkPis fs(ESort s)) ==>
   source_nestArity ctx n=LENGTH ps+LENGTH fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_NEST_ARITY;GSYM SOURCE_MK_PIS_APPEND;SOURCE_PI_BINDERS_MK_SORT;FST;LENGTH_APPEND]);;
let source_restored_leaf_shape_theorems=[
 "SOURCE_RESTORED_NAMED_LEAF",SOURCE_RESTORED_NAMED_LEAF;
 "SOURCE_RESTORED_HOLE_PI_ARITY",SOURCE_RESTORED_HOLE_PI_ARITY;
 "SOURCE_STORED_NEST_ARITY",SOURCE_STORED_NEST_ARITY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RESTORED LEAF SHAPE VERIFIED] %s\n%!" name)source_restored_leaf_shape_theorems;;
