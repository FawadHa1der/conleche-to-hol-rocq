(* K53's actual erased-field equality transfers the checked named-leaf
   arity to the generated call's parameter and index application. *)
open Con_leche;;
open Source_leaf_arity_property;;
open Source_erased_return_shape;;
open Source_literal_formers;;
open Source_checked_return_prefix;;
let SOURCE_NAMED_OCC_ERASE = prove
 (`!e names. source_nestOcc names 0 0(source_eraseFVarTys e) <=> source_nestOcc names 0 0 e`,
  MATCH_MP_TAC expr_INDUCT THEN
  REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_NEST_OCC;LT] THEN
  REWRITE_TAC[GSYM SOURCE_ERASE_FVAR_TYS] THEN MESON_TAC[]);;
let SOURCE_ERASE_CONST_REFLECT = prove
 (`!e n us. source_eraseFVarTys e=EConst n us ==> e=EConst n us`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;distinctness "kexpr"]);;
let SOURCE_NAMED_APPLICATION_RESULT = prove
 (`!n us args. source_piResult(mkAppN(EConst n us)args)=mkAppN(EConst n us)args`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_PI_RESULT_NONPI THEN
  MP_TAC(SPECL[`args:kexpr list`;`EConst n us`]SOURCE_MKAPPN_HEAD) THEN
  REWRITE_TAC[getAppFn] THEN MESON_TAC[getAppFn;distinctness "kexpr"]);;
let SOURCE_NAMED_OCC_APPLY = prove
 (`!args e names. source_nestOcc names 0 0 e ==> source_nestOcc names 0 0(mkAppN e args)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[mkAppN] THEN ASM_MESON_TAC[SOURCE_NEST_OCC]);;
let SOURCE_NAMED_OCC_TELESCOPE = prove
 (`!ds e names. source_nestOcc names 0 0 e ==> source_nestOcc names 0 0(source_mkPis ds e)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_MK_PIS] THEN ASM_MESON_TAC[SOURCE_NEST_OCC]);;
let SOURCE_ERASED_NAMED_TELESCOPE_SHAPE = prove
 (`!field ds n us args. source_eraseFVarTys field=source_eraseFVarTys(source_mkPis ds(mkAppN(EConst n us)args)) ==>
   getAppFn(source_piResult field)=EConst n us /\ LENGTH(getAppArgs(source_piResult field))=LENGTH args`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_ERASE_CONST_REFLECT THEN
    MP_TAC(AP_TERM `\e:kexpr. getAppFn(source_piResult e)`
     (ASSUME `source_eraseFVarTys field=source_eraseFVarTys(source_mkPis ds(mkAppN(EConst n us)args))`)) THEN
    REWRITE_TAC[GSYM SOURCE_ERASE_PI_RESULT;SOURCE_ERASE_APP_HEAD;SOURCE_PI_RESULT_MK_PIS;
     SOURCE_NAMED_APPLICATION_RESULT;SOURCE_MKAPPN_HEAD;getAppFn] THEN
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS];
    MP_TAC(AP_TERM `\e:kexpr. LENGTH(getAppArgs(source_piResult e))`
     (ASSUME `source_eraseFVarTys field=source_eraseFVarTys(source_mkPis ds(mkAppN(EConst n us)args))`)) THEN
    REWRITE_TAC[GSYM SOURCE_ERASE_PI_RESULT;SOURCE_ERASE_APP_ARGS;LENGTH_MAP;SOURCE_PI_RESULT_MK_PIS;
     SOURCE_NAMED_APPLICATION_RESULT;SOURCE_MKAPPN_ARGS;getAppArgs;APPEND]]);;
let SOURCE_K53_FIELD_INDEX_COUNT = prove
 (`!field ds names n us params indices np ni.
   source_fieldLeafArity names n(np+ni)field /\
   source_eraseFVarTys field=source_eraseFVarTys(source_mkPis ds(mkAppN(EConst n us)(APPEND params indices))) /\
   source_nestOcc names 0 0(mkAppN(EConst n us)params) /\ LENGTH params=np ==>
   LENGTH indices=ni`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`field:kexpr`;`ds:kexpr list`;`n:kname`;`us:klevel list`;`APPEND(params:kexpr list)indices`]
   SOURCE_ERASED_NAMED_TELESCOPE_SHAPE) THEN ASM_REWRITE_TAC[LENGTH_APPEND] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nestOcc names 0 0(field:kexpr)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM SOURCE_NAMED_OCC_ERASE] THEN
    ONCE_REWRITE_TAC[ASSUME `source_eraseFVarTys field=source_eraseFVarTys(source_mkPis ds(mkAppN(EConst n us)(APPEND params indices)))`] THEN
    REWRITE_TAC[SOURCE_NAMED_OCC_ERASE] THEN
    MATCH_MP_TAC SOURCE_NAMED_OCC_TELESCOPE THEN REWRITE_TAC[MKAPPN_APPEND] THEN
    MATCH_MP_TAC SOURCE_NAMED_OCC_APPLY THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(getAppArgs(source_piResult field))=np+ni` ASSUME_TAC THENL
   [UNDISCH_TAC `source_fieldLeafArity names n(np+ni)field` THEN REWRITE_TAC[SOURCE_FIELD_LEAF_ARITY] THEN
    DISCH_THEN(MP_TAC o SPEC `us:klevel list`) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_MESON_TAC[EQ_ADD_LCANCEL]);;
let source_k53_leaf_arity_theorems=[
 "SOURCE_NAMED_OCC_ERASE",SOURCE_NAMED_OCC_ERASE;
 "SOURCE_ERASE_CONST_REFLECT",SOURCE_ERASE_CONST_REFLECT;
 "SOURCE_NAMED_APPLICATION_RESULT",SOURCE_NAMED_APPLICATION_RESULT;
 "SOURCE_NAMED_OCC_APPLY",SOURCE_NAMED_OCC_APPLY;
 "SOURCE_NAMED_OCC_TELESCOPE",SOURCE_NAMED_OCC_TELESCOPE;
 "SOURCE_ERASED_NAMED_TELESCOPE_SHAPE",SOURCE_ERASED_NAMED_TELESCOPE_SHAPE;
 "SOURCE_K53_FIELD_INDEX_COUNT",SOURCE_K53_FIELD_INDEX_COUNT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE K53 LEAF ARITY VERIFIED] %s\n%!" name)source_k53_leaf_arity_theorems;;
