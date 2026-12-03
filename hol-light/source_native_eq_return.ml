(* Reflexivity's original raw telescope satisfies the exact constructor
   return guard, including the real opened parameter annotations. *)
open Con_leche;;
open Source_native_eq_datum;;
open Source_native_eq_signature;;
open Source_stored_lfp_data;;
open Source_stored_ctor_return_guards;;
open Source_stored_ctor_return_arities;;
open Source_ctor_return_guards;;
open Source_block_constructors;;
open Source_block_telescope;;
open Source_block_shape;;
open Source_nest_syntax;;
open Source_syntax;;
open Source_list_inst;;
open Source_resolution_syntax;;
open Source_declaration_checks;;
open Source_canon;;
let SOURCE_NATIVE_EQ_RAW_RETURN = prove
 (`!env. source_ctorReturnChecked env eqName[uParamName]2 1
   (MK_constant_val eqReflName[uParamName]e_reflType)0`,
  GEN_TAC THEN REWRITE_TAC[SOURCE_CTOR_RETURN_CHECKED;cv_type] THEN
  MAP_EVERY EXISTS_TAC[
   `([ESort(LParam uParamName);EBVar 0],e_ap3(EConst eqName[LParam uParamName])(EBVar 1)(EBVar 0)(EBVar 0))`;
   `[EFVar 0(ESort(LParam uParamName));EFVar 1(EFVar 0(ESort(LParam uParamName)))]`;
   `e_ap3(EConst eqName[LParam uParamName])(EFVar 0(ESort(LParam uParamName)))
     (EFVar 1(EFVar 0(ESort(LParam uParamName))))(EFVar 1(EFVar 0(ESort(LParam uParamName))))`;
   `[]:kexpr list`;
   `e_ap3(EConst eqName[LParam uParamName])(EFVar 0(ESort(LParam uParamName)))
     (EFVar 1(EFVar 0(ESort(LParam uParamName))))(EFVar 1(EFVar 0(ESort(LParam uParamName))))`] THEN
  REWRITE_TAC[e_reflType;e_ap3;e_ap2;e_eqConst;e_u;SOURCE_STRIP_PIS;SOURCE_CTOR_RESID_OK;
   SOURCE_OPEN_PIS_FVARS;SOURCE_OPTION_BIND;SOURCE_OPTION_MAP;SOURCE_INST1;
   getAppFn;getAppArgs;SOURCE_TAKE;SOURCE_DROP;SOURCE_STRUCT_PS;list_of_seq;MAP;I_THM;
   APPEND;LENGTH;FST;SND;SOURCE_CONSTS_RESOLVE;ALL;num_CONV `2`;ONE;ADD_CLAUSES;SUB_0;SUC_SUB1] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[SOURCE_OPTION_MAP;SOURCE_OPTION_BIND;SOURCE_INST1;SOURCE_TAKE;SOURCE_DROP;
   FST;SND;SOURCE_CONSTS_RESOLVE;ALL;APPEND;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;
let SOURCE_NATIVE_EQ_CTOR_RETURN_GUARD = prove
 (`!S cval env. source_lfpCtorReturnGuard(source_nativeEqDatum S cval env)0
   (MK_constant_val eqReflName[uParamName]e_reflType)0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_CTOR_RETURN_GUARD;SOURCE_NATIVE_EQ_DATUM_RAW;
   cv_lparams;LENGTH;GSYM ONE;GSYM(num_CONV `2`)] THEN
  MAP_EVERY EXISTS_TAC[`env:kenv`;`eqName`;`1`] THEN
  REWRITE_TAC[SOURCE_FIND_INDEX;SOURCE_NATIVE_EQ_RAW_RETURN]);;
let SOURCE_NATIVE_EQ_CTOR_RETURN_ARITY = prove
 (`!S cval env. source_lfpCtorReturnArity(source_nativeEqDatum S cval env)0
   (MK_constant_val eqReflName[uParamName]e_reflType)0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_CTOR_RETURN_ARITY;SOURCE_NATIVE_EQ_DATUM_RAW;
   cv_lparams;LENGTH;GSYM ONE;GSYM(num_CONV `2`)] THEN
  MAP_EVERY EXISTS_TAC[`env:kenv`;`eqName`] THEN
  REWRITE_TAC[SOURCE_FIND_INDEX;SOURCE_NATIVE_EQ_RAW_RETURN]);;
let SOURCE_NATIVE_EQ_CTOR_RETURN_GUARDS = prove
 (`!S cval env out. Env_find out eqReflName=SOME e_reflRaw ==>
   source_lfpCtorReturnGuards(source_nativeEqDatum S cval env)out`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_LFP_CTOR_RETURN_GUARDS;
   SOURCE_NATIVE_EQ_DATUM_RAW;SOURCE_NATIVE_EQ_NTH_SINGLETON;SOURCE_LFP_MEMBERS;LENGTH;GSYM ONE] THEN
  MAP_EVERY X_GEN_TAC[`m:num`;`j:num`;`fs:kexpr list`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `m=0` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `m<1` THEN REWRITE_TAC[ONE;LT;LT_0];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`MK_constant_val eqReflName[uParamName]e_reflType`;`0`] THEN
  ASM_REWRITE_TAC[SOURCE_NATIVE_EQ_DATUM_RAW;cv_name;LENGTH;e_reflRaw;num_CONV `2`;ONE;
   SOURCE_NATIVE_EQ_CTOR_RETURN_GUARD]);;
let SOURCE_NATIVE_EQ_CTOR_RETURN_ARITIES = prove
 (`!S cval env out. Env_find out eqReflName=SOME e_reflRaw ==>
   source_lfpCtorReturnArities(source_nativeEqDatum S cval env)out`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_LFP_CTOR_RETURN_ARITIES;
   SOURCE_NATIVE_EQ_DATUM_RAW;SOURCE_NATIVE_EQ_NTH_SINGLETON;SOURCE_LFP_MEMBERS;LENGTH;GSYM ONE] THEN
  MAP_EVERY X_GEN_TAC[`m:num`;`j:num`;`fs:kexpr list`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `m=0` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `m<1` THEN REWRITE_TAC[ONE;LT;LT_0];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`MK_constant_val eqReflName[uParamName]e_reflType`;`0`] THEN
  ASM_REWRITE_TAC[SOURCE_NATIVE_EQ_DATUM_RAW;cv_name;LENGTH;e_reflRaw;num_CONV `2`;ONE;
   SOURCE_NATIVE_EQ_CTOR_RETURN_ARITY]);;
let source_native_eq_return_theorems=[
 "SOURCE_NATIVE_EQ_RAW_RETURN",SOURCE_NATIVE_EQ_RAW_RETURN;
 "SOURCE_NATIVE_EQ_CTOR_RETURN_GUARD",SOURCE_NATIVE_EQ_CTOR_RETURN_GUARD;
 "SOURCE_NATIVE_EQ_CTOR_RETURN_ARITY",SOURCE_NATIVE_EQ_CTOR_RETURN_ARITY;
 "SOURCE_NATIVE_EQ_CTOR_RETURN_GUARDS",SOURCE_NATIVE_EQ_CTOR_RETURN_GUARDS;
 "SOURCE_NATIVE_EQ_CTOR_RETURN_ARITIES",SOURCE_NATIVE_EQ_CTOR_RETURN_ARITIES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NATIVE EQ RETURN VERIFIED] %s\n%!" name)source_native_eq_return_theorems;;
