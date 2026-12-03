(* Native Eq metadata agrees with the stored raw parameter/index telescope. *)
open Con_leche;;
open Source_syntax;;
open Source_stored_lfp_data;;
open Source_list_inst;;

open Source_native_eq_datum;;
open Source_stored_lfp_signature;;
open Source_stored_lfp_parameters;;
open Source_former_parameters;;
open Source_former_results;;
open Source_block_shape;;
open Source_block_constructors;;
open Source_constants;;
open Source_parameters;;
open Source_declaration_checks;;
open Source_resolution_syntax;;
open Source_block_telescope;;
open Source_field_checked;;
let SOURCE_NATIVE_EQ_NTH_SINGLETON = prove
 (`!x:A. !j y. source_nthOption[x]j=SOME y <=> j=0 /\ y=x`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `j:num` num_CASES) THEN
  REWRITE_TAC[SOURCE_NTH_OPTION_CONS;SOURCE_NTH_OPTION;LENGTH;LT;NOT_SUC;distinctness "option";injectivity "option"] THEN MESON_TAC[]);;
let SOURCE_NATIVE_EQ_PARAMETER_COHERENCE = prove
 (`!S cval env. source_lfpParameterCoherence S(source_nativeEqDatum S cval env)`,
  REWRITE_TAC[SOURCE_LFP_PARAMETER_COHERENCE;SOURCE_NATIVE_EQ_DATUM;SOURCE_LFP_OWNPARAMS;SOURCE_LFP_PARAMS]);;
let SOURCE_NATIVE_EQ_FORMER_ENTRY = prove
 (`!S cval env out. Env_find out eqName=SOME eqCI ==>
   source_lfpFormerEntry(source_nativeEqDatum S cval env)out 0 eqName
    (MK_constant_val eqName[uParamName]eqType)
    (MK_ind_caps F NAnon 0 0 F 0 T(SOME[])[eqName]2[eqReflName])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_LFP_FORMER_ENTRY;SOURCE_NATIVE_EQ_DATUM;SOURCE_LFP_NAMES;SOURCE_LFP_PARAMS;
   SOURCE_LFP_CTORNAMES;SOURCE_LFP_OWNPARAMS;SOURCE_LFP_INDICES;SOURCE_LFP_LEVEL;SOURCE_LFP_SORT;
   SOURCE_LFP_FROZENENV;caps_all;caps_nparams;caps_ctors;cv_name;cv_lparams;cv_type] THEN
  ASM_REWRITE_TAC[GSYM eqCI] THEN
  REWRITE_TAC[SOURCE_FORMER_PARAMETERS;SOURCE_FORMER_INDICES;SOURCE_FORMER_SORT;cv_type;eqType;
   SOURCE_PI_BINDERS;FST;SND;SOURCE_TAKE;SOURCE_DROP;SOURCE_MK_PIS;LENGTH;LEVEL_EVAL;
   SOURCE_CLOSED_WITH_PARAMS;SOURCE_EXPR_PARAMS;SOURCE_LEVEL_PARAMS;SOURCE_FVARRANGE;SOURCE_BVARBOUND;
   SOURCE_NAME_NODUP;SOURCE_CONSTS_RESOLVE;ALL;MEM;num_CONV `2`;ONE] THEN
  CONV_TAC NUM_REDUCE_CONV);;
let SOURCE_NATIVE_EQ_FORMER_SYNTAX = prove
 (`!S cval env out. Env_find out eqName=SOME eqCI ==>
   source_lfpFormerSyntax(source_nativeEqDatum S cval env)out /\
   source_lfpLevelParams(source_nativeEqDatum S cval env)out`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_LFP_FORMER_SYNTAX;SOURCE_LFP_LEVEL_PARAMS;SOURCE_NATIVE_EQ_DATUM_RAW;
   SOURCE_NATIVE_EQ_NTH_SINGLETON] THEN CONJ_TAC THEN MAP_EVERY X_GEN_TAC[`m:num`;`n:kname`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC[`MK_constant_val eqName[uParamName]eqType`;
    `MK_ind_caps F NAnon 0 0 F 0 T(SOME[])[eqName]2[eqReflName]`] THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_NATIVE_EQ_FORMER_ENTRY THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[GSYM eqCI;SOURCE_NATIVE_EQ_DATUM;SOURCE_LFP_LPARAMS;cv_lparams]]);;
let source_native_eq_signature_theorems=[
 "SOURCE_NATIVE_EQ_NTH_SINGLETON",SOURCE_NATIVE_EQ_NTH_SINGLETON;
 "SOURCE_NATIVE_EQ_PARAMETER_COHERENCE",SOURCE_NATIVE_EQ_PARAMETER_COHERENCE;
 "SOURCE_NATIVE_EQ_FORMER_ENTRY",SOURCE_NATIVE_EQ_FORMER_ENTRY;
 "SOURCE_NATIVE_EQ_FORMER_SYNTAX",SOURCE_NATIVE_EQ_FORMER_SYNTAX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NATIVE EQ SIGNATURE VERIFIED] %s\n%!" name)source_native_eq_signature_theorems;;
