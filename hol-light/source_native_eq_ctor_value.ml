(* Native reflexivity is the original proof point, whose application
   remains that point and agrees with the concrete Eq datum's injection. *)
open Con_leche;;
open Spine_model;;
open Source_native_eq_datum;;
open Source_native_eq_signature;;
open Source_stored_lfp_data;;
open Source_stored_ctor_values;;
let SOURCE_NATIVE_EQ_CTOR_VALUE = prove
 (`!S cval env m j cv. SetTheory S ==>
   source_lfpCtorValue S(source_nativeEqDatum S cval env)m j cv(\phi:kname->num. st_pt S)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_LFP_CTOR_VALUE;LET_DEF;LET_END_DEF] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SPINE_APPS_PT;SOURCE_NATIVE_EQ_DATUM;SOURCE_LFP_INJECTION]);;
let SOURCE_NATIVE_EQ_CTOR_VALUES = prove
 (`!S cval env out nextval. SetTheory S /\ Env_find out eqReflName=SOME e_reflRaw /\
   (!phi. nextval eqReflName phi=st_pt S) ==>
   source_lfpCtorValues S(source_nativeEqDatum S cval env)nextval out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_LFP_CTOR_VALUES;SOURCE_NATIVE_EQ_DATUM_RAW;SOURCE_NATIVE_EQ_NTH_SINGLETON] THEN
  MAP_EVERY X_GEN_TAC[`m:num`;`j:num`;`fs:kexpr list`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC[`MK_constant_val eqReflName[uParamName]e_reflType`;`0`] THEN
  ASM_REWRITE_TAC[SOURCE_NATIVE_EQ_DATUM_RAW;cv_name;LENGTH;e_reflRaw;num_CONV `2`;ONE] THEN
  MATCH_MP_TAC SOURCE_LFP_CTOR_VALUE_EQ THEN EXISTS_TAC `\phi:kname->num. st_pt S` THEN
  ASM_SIMP_TAC[SOURCE_NATIVE_EQ_CTOR_VALUE]);;
let source_native_eq_ctor_value_theorems=[
 "SOURCE_NATIVE_EQ_CTOR_VALUE",SOURCE_NATIVE_EQ_CTOR_VALUE;
 "SOURCE_NATIVE_EQ_CTOR_VALUES",SOURCE_NATIVE_EQ_CTOR_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NATIVE EQ CTOR VALUE VERIFIED] %s\n%!" name)source_native_eq_ctor_value_theorems;;
