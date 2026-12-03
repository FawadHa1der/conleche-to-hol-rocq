(* Eq's finite raw tables and canonical reflexivity result are retained
   literally, alongside its original proof-valued carrier. *)
open Con_leche;;
open Source_native_eq_datum;;
open Source_native_eq_signature;;
open Source_native_eq_canonical;;
open Source_stored_lfp_data;;
open Source_stored_lfp_shape;;
open Source_stored_ctor_syntax;;
open Source_stored_ctor_results;;
open Source_accepted_stored_field_bounds;;
open Source_constructor_reading_parts;;
open Source_block_shape;;
open Source_nest_context;;
open Source_list_inst;;
open Source_syntax;;
open Source_declaration_checks;;
let SOURCE_NATIVE_EQ_TABLE_SHAPE = prove
 (`!S cval env. source_lfpTableShape(source_nativeEqDatum S cval env)`,
  REWRITE_TAC[SOURCE_LFP_TABLE_SHAPE;SOURCE_NATIVE_EQ_DATUM_RAW;SOURCE_NAME_NODUP;MEM;LENGTH]);;
let SOURCE_NATIVE_EQ_FIELD_BOUNDS = prove
 (`!S cval env. source_lfpFieldBounds S(source_nativeEqDatum S cval env)`,
  REWRITE_TAC[SOURCE_LFP_FIELD_BOUNDS;SOURCE_NATIVE_EQ_DATUM_LEVEL]);;
let SOURCE_NATIVE_EQ_CTOR_SYNTAX = prove
 (`!S cval env out. Env_find out eqReflName=SOME e_reflRaw ==>
   source_lfpCtorSyntax(source_nativeEqDatum S cval env)out`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_LFP_CTOR_SYNTAX;
   SOURCE_NATIVE_EQ_DATUM_RAW;SOURCE_NATIVE_EQ_NTH_SINGLETON] THEN
  MAP_EVERY X_GEN_TAC[`m:num`;`j:num`;`fs:kexpr list`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC[`MK_constant_val eqReflName[uParamName]e_reflType`;`0`] THEN
  ASM_REWRITE_TAC[SOURCE_NATIVE_EQ_DATUM_RAW;cv_name;LENGTH;e_reflRaw;num_CONV `2`;ONE;
   SOURCE_NATIVE_EQ_REFL_RAW_SYNTAX;SOURCE_NATIVE_EQ_CANONICAL_SUPPORT]);;
let SOURCE_NATIVE_EQ_CTOR_RESULT = prove
 (`!S cval env m. source_lfpCtorResult(source_nativeEqDatum S cval env)m 0
    (MK_constant_val eqReflName[uParamName]e_reflType)0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_CTOR_RESULT;SOURCE_NATIVE_EQ_DATUM_RAW;
   SOURCE_LFP_MEMBERS;LENGTH;cv_lparams;cv_type;MAP;GSYM ONE;GSYM(num_CONV `2`)] THEN
  EXISTS_TAC `EApp(EFVar 2(ESort LZero))(EFVar 1(ESort LZero))` THEN
  REWRITE_TAC[SOURCE_NATIVE_EQ_CANONICAL_CREST;SOURCE_GET_DEFAULT;LENGTH;EL;HD;TL;
   SOURCE_READ_CTOR_RESULTS;SOURCE_READ_CTOR_PARTS;SOURCE_READ_AT;SOURCE_CLOSEN;
   SOURCE_STRIP_PIS;FST;SND;getAppArgs;APPEND;ADD_CLAUSES;num_CONV `2`;ONE] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[SOURCE_STRIP_PIS;FST;SND;getAppArgs;APPEND] THEN
  CONV_TAC NUM_REDUCE_CONV);;
let SOURCE_NATIVE_EQ_CTOR_RESULTS = prove
 (`!S cval env out. Env_find out eqReflName=SOME e_reflRaw ==>
   source_lfpCtorResults(source_nativeEqDatum S cval env)out`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_LFP_CTOR_RESULTS;
   SOURCE_NATIVE_EQ_DATUM_RAW;SOURCE_NATIVE_EQ_NTH_SINGLETON] THEN
  MAP_EVERY X_GEN_TAC[`m:num`;`j:num`;`fs:kexpr list`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC[`MK_constant_val eqReflName[uParamName]e_reflType`;`0`] THEN
  ASM_REWRITE_TAC[SOURCE_NATIVE_EQ_DATUM_RAW;cv_name;LENGTH;e_reflRaw;num_CONV `2`;ONE;
   SOURCE_NATIVE_EQ_CTOR_RESULT]);;
let source_native_eq_companions_theorems=[
 "SOURCE_NATIVE_EQ_TABLE_SHAPE",SOURCE_NATIVE_EQ_TABLE_SHAPE;
 "SOURCE_NATIVE_EQ_FIELD_BOUNDS",SOURCE_NATIVE_EQ_FIELD_BOUNDS;
 "SOURCE_NATIVE_EQ_CTOR_SYNTAX",SOURCE_NATIVE_EQ_CTOR_SYNTAX;
 "SOURCE_NATIVE_EQ_CTOR_RESULT",SOURCE_NATIVE_EQ_CTOR_RESULT;
 "SOURCE_NATIVE_EQ_CTOR_RESULTS",SOURCE_NATIVE_EQ_CTOR_RESULTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NATIVE EQ COMPANIONS VERIFIED] %s\n%!" name)source_native_eq_companions_theorems;;
