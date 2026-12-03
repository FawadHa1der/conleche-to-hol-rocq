(* Reflexivity's literal parameter prefix is Eq's frozen parameter
   telescope; installed readings retain it through actual name preservation. *)
open Con_leche;;
open Source_native_eq_datum;;
open Source_native_eq_signature;;
open Source_stored_ctor_parameters;;
open Source_stored_lfp_data;;
open Source_former_parameters;;
open Source_block_shape;;
open Source_list_inst;;
open Source_resolution_syntax;;
open Source_declaration_checks;;
let SOURCE_NATIVE_EQ_CTOR_FROZEN_PARAMETERS = prove
 (`!S cval env. source_lfpCtorParamLaw S(source_nativeEqDatum S cval env)
   (MK_constant_val eqReflName[uParamName]e_reflType)cval env`,
  REWRITE_TAC[SOURCE_LFP_CTOR_PARAM_LAW;SOURCE_NATIVE_EQ_DATUM_RAW;cv_lparams;cv_type;
   SOURCE_FORMER_PARAMETERS;SOURCE_PI_BINDERS;SOURCE_TAKE;LENGTH;FST;SND;
   e_reflType;e_ap3;e_ap2;e_eqConst;e_u;SOURCE_CONSTS_RESOLVE;ALL;num_CONV `2`;ONE;
   SUB_0;SUC_SUB1;NOT_SUC]);;
let SOURCE_NATIVE_EQ_CTOR_PARAMETERS = prove
 (`!S cval env out nextval. Env_find out eqReflName=SOME e_reflRaw /\
   source_retainedNames cval env nextval out ==>
   source_lfpCtorParameters S(source_nativeEqDatum S cval env)nextval out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_LFP_CTOR_PARAMETERS;
   SOURCE_NATIVE_EQ_DATUM_RAW;SOURCE_NATIVE_EQ_NTH_SINGLETON] THEN
  MAP_EVERY X_GEN_TAC[`m:num`;`j:num`;`fs:kexpr list`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC[`MK_constant_val eqReflName[uParamName]e_reflType`;`0`] THEN
  ASM_REWRITE_TAC[SOURCE_NATIVE_EQ_DATUM_RAW;cv_name;LENGTH;e_reflRaw;num_CONV `2`;ONE] THEN
  MATCH_MP_TAC SOURCE_LFP_CTOR_PARAM_LAW_RETAINED THEN
  MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN
  ASM_REWRITE_TAC[SOURCE_NATIVE_EQ_CTOR_FROZEN_PARAMETERS]);;
let source_native_eq_parameters_theorems=[
 "SOURCE_NATIVE_EQ_CTOR_FROZEN_PARAMETERS",SOURCE_NATIVE_EQ_CTOR_FROZEN_PARAMETERS;
 "SOURCE_NATIVE_EQ_CTOR_PARAMETERS",SOURCE_NATIVE_EQ_CTOR_PARAMETERS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NATIVE EQ PARAMETERS VERIFIED] %s\n%!" name)source_native_eq_parameters_theorems;;
