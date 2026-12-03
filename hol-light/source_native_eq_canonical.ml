(* The original reflexivity signature has the exact canonical Eq crest.
   Its remaining syntax uses only the parameter and former placeholders. *)
open Con_leche;;
open Level_compare;;
open Source_native_eq_datum;;
open Source_stored_ctor_syntax;;
open Source_nest_context;;
open Source_nest_syntax;;
open Source_block_shape;;
open Source_syntax;;
open Source_canon;;
open Source_declaration_checks;;
open Source_resolution_syntax;;
open Source_constants;;
open Source_parameters;;
let SOURCE_NATIVE_EQ_CANONICAL_CREST = prove
 (`source_nestCanonCrest[eqName][LParam uParamName]2
   (source_instantiateLevels[uParamName][LParam uParamName]e_reflType)=
   SOME(EApp(EFVar 2(ESort LZero))(EFVar 1(ESort LZero)))`,
  REWRITE_TAC[SOURCE_NEST_CANON_CREST;SOURCE_NEST_PHS;LENGTH;list_of_seq;MAP;APPEND;
   SOURCE_INSTANTIATELEVELS;e_reflType;e_ap3;e_ap2;e_eqConst;e_u;UC_SUBST;UC_SUBST_GO;UC_SUBST_HEAD;
   SOURCE_INST_PIS_WITH;SOURCE_INST1;SOURCE_OPTION_MAP;SOURCE_REPLACE_APPS;SOURCE_APP_HOLE;SOURCE_PH_APP;
   SOURCE_OPTION_BIND;SOURCE_NEST_CANON_SUB;SOURCE_FIND_INDEX;num_CONV `2`;ONE;FST;SND;
   EL;HD;TL;ADD_CLAUSES;LT;SUC_INJ;NOT_SUC;SUB_0;SUC_SUB1] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[SOURCE_OPTION_MAP;SOURCE_FIND_INDEX;ADD_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV);;
let SOURCE_NATIVE_EQ_REFL_RAW_SYNTAX = prove
 (`source_lfpCtorRawSyntax(MK_constant_val eqReflName[uParamName]e_reflType)`,
  REWRITE_TAC[SOURCE_LFP_CTOR_RAW_SYNTAX;cv_lparams;cv_type;SOURCE_CLOSED_WITH_PARAMS;
   SOURCE_EXPR_PARAMS;SOURCE_LEVEL_PARAMS;SOURCE_FVARRANGE;SOURCE_BVARBOUND;SOURCE_NAME_NODUP;
   e_reflType;e_ap3;e_ap2;e_eqConst;e_u;ALL;MEM;num_CONV `2`;ONE] THEN
  CONV_TAC NUM_REDUCE_CONV);;
let SOURCE_NATIVE_EQ_CANONICAL_SUPPORT = prove
 (`!S cval env.
   source_lfpCtorUniform(source_nativeEqDatum S cval env)
    (MK_constant_val eqReflName[uParamName]e_reflType) /\
   source_lfpCtorCanonicalSupport(source_nativeEqDatum S cval env)
    (MK_constant_val eqReflName[uParamName]e_reflType)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_CTOR_UNIFORM;SOURCE_LFP_CTOR_CANONICAL_SUPPORT;
   SOURCE_NATIVE_EQ_DATUM_RAW;cv_lparams;cv_type;MAP;LENGTH;GSYM ONE;GSYM(num_CONV `2`);
   SOURCE_NATIVE_EQ_CANONICAL_CREST;injectivity "option"] THEN
  CONJ_TAC THEN X_GEN_TAC `canon:kexpr` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[SOURCE_NEST_OCC;SOURCE_CONSTS_RESOLVE;ALL;MEM;LT_REFL;LE_0] THEN
  CONV_TAC NUM_REDUCE_CONV);;
let source_native_eq_canonical_theorems=[
 "SOURCE_NATIVE_EQ_CANONICAL_CREST",SOURCE_NATIVE_EQ_CANONICAL_CREST;
 "SOURCE_NATIVE_EQ_REFL_RAW_SYNTAX",SOURCE_NATIVE_EQ_REFL_RAW_SYNTAX;
 "SOURCE_NATIVE_EQ_CANONICAL_SUPPORT",SOURCE_NATIVE_EQ_CANONICAL_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NATIVE EQ CANONICAL VERIFIED] %s\n%!" name)source_native_eq_canonical_theorems;;
