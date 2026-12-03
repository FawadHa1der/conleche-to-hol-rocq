(* Native reflexivity has an empty field telescope. Its exact canonical
   crest supplies a genuine stored constructor-domain companion. *)
open Con_leche;;
open Level_compare;;
open Source_native_eq_datum;;
open Source_native_eq_signature;;
open Source_stored_lfp_ctor_domains;;
open Source_stored_lfp_data;;
open Source_nest_context;;
open Source_nest_syntax;;
open Source_block_telescope;;
open Source_block_shape;;
open Source_syntax;;
open Source_canon;;
open Source_bound_variables;;
open Source_variable_context;;
open Source_hole_telescope;;
open Source_field_reading_equality;;
let SOURCE_NATIVE_EQ_PLACEHOLDERS = prove
 (`source_boundVariables[EFVar 0(ESort LZero);EFVar 1(ESort LZero);EFVar 2(ESort LZero)]`,
  REWRITE_TAC[SOURCE_BOUND_VARIABLES;SOURCE_NTH_OPTION_RUN;LENGTH] THEN
  MAP_EVERY X_GEN_TAC[`i:num`;`x:kexpr`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `i=0 \/ i=1 \/ i=2` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `i<SUC(SUC(SUC 0))` THEN REWRITE_TAC[LT;GSYM ONE;GSYM(num_CONV `2`)] THEN MESON_TAC[];ALL_TAC;ALL_TAC;ALL_TAC] THEN
  UNDISCH_TAC `EL i[EFVar 0(ESort LZero);EFVar 1(ESort LZero);EFVar 2(ESort LZero)]=x` THEN
  ASM_REWRITE_TAC[num_CONV `2`;ONE;EL;HD;TL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  EXISTS_TAC `ESort LZero` THEN ASM_REWRITE_TAC[SOURCE_FRAME;SOURCE_WSCOPED;SOURCE_FVARRANGE;
   SOURCE_BVARBOUND;SOURCE_LEAVES_BOUNDED;SOURCE_KNOWN_VARIABLES;SOURCE_FVARLEAVES;MEM;LE_0]);;
let SOURCE_NATIVE_EQ_CREST = prove
 (`source_nestCrest[eqName][LParam uParamName]
   [EFVar 0(ESort LZero);EFVar 1(ESort LZero)][EFVar 2(ESort LZero)]
   (source_instantiateLevels[uParamName][LParam uParamName]e_reflType)=
   SOME(EApp(EFVar 2(ESort LZero))(EFVar 1(ESort LZero)))`,
  REWRITE_TAC[SOURCE_NEST_CREST;SOURCE_NEST_CANON_CREST;SOURCE_NEST_PHS;LENGTH;list_of_seq;MAP;APPEND;
   SOURCE_INSTANTIATELEVELS;e_reflType;e_ap3;e_ap2;e_eqConst;e_u;UC_SUBST;UC_SUBST_GO;UC_SUBST_HEAD;
   SOURCE_INST_PIS_WITH;SOURCE_INST1;SOURCE_OPTION_MAP;SOURCE_REPLACE_APPS;SOURCE_APP_HOLE;SOURCE_PH_APP;
   SOURCE_OPTION_BIND;SOURCE_NEST_CANON_SUB;SOURCE_FIND_INDEX;SOURCE_REPLACE_FVARS;SOURCE_NEST_KEY_MAP;
   SOURCE_NTH_OPTION;num_CONV `2`;ONE;FST;SND;EL;HD;TL;ADD_CLAUSES;LT;SUC_INJ;NOT_SUC;SUB_0;SUC_SUB1] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_NEST_KEY_MAP;SOURCE_NTH_OPTION;LENGTH;EL;HD;TL;
   LT;SUC_INJ;NOT_SUC;ONE;num_CONV `2`;SUB_0] THEN CONV_TAC NUM_REDUCE_CONV);;
let SOURCE_NATIVE_EQ_CTOR_DOMAIN = prove
 (`!S cval env m. source_lfpCtorDomain S(source_nativeEqDatum S cval env)m 0
   (MK_constant_val eqReflName[uParamName]e_reflType)0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_CTOR_DOMAIN;SOURCE_NATIVE_EQ_DATUM_RAW;
   SOURCE_LFP_MEMBERS;LENGTH;cv_lparams;cv_type] THEN
  MAP_EVERY EXISTS_TAC[`[EFVar 0(ESort LZero);EFVar 1(ESort LZero)]`;
   `[EFVar 2(ESort LZero)]`;`EApp(EFVar 2(ESort LZero))(EFVar 1(ESort LZero))`] THEN
  REWRITE_TAC[LENGTH;APPEND;MAP;SOURCE_NATIVE_EQ_PLACEHOLDERS;SOURCE_NATIVE_EQ_CREST;SOURCE_OPEN_PIS_FVARS;
   injectivity "option";PAIR_EQ;SOURCE_NATIVE_EQ_NTH_SINGLETON] THEN
  CONJ_TAC THENL [MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `[]:kexpr list=fvs` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC `fs:kexpr list=[]` THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SOURCE_READ_FIELDS;MAP;SOURCE_FIELDS_EQUAL]);;
let SOURCE_NATIVE_EQ_CONSTRUCTOR_DOMAINS = prove
 (`!S cval env out. Env_find out eqReflName=SOME e_reflRaw ==>
   source_lfpConstructorDomains S(source_nativeEqDatum S cval env)out`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_LFP_CONSTRUCTOR_DOMAINS;
   SOURCE_NATIVE_EQ_DATUM_RAW;SOURCE_NATIVE_EQ_NTH_SINGLETON] THEN
  MAP_EVERY X_GEN_TAC[`m:num`;`j:num`;`fs:kexpr list`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC[`MK_constant_val eqReflName[uParamName]e_reflType`;`0`] THEN
  ASM_REWRITE_TAC[SOURCE_NATIVE_EQ_DATUM_RAW;cv_name;LENGTH;e_reflRaw;
   SOURCE_NATIVE_EQ_CTOR_DOMAIN;num_CONV `2`;ONE]);;
let source_native_eq_ctor_domain_theorems=[
 "SOURCE_NATIVE_EQ_PLACEHOLDERS",SOURCE_NATIVE_EQ_PLACEHOLDERS;
 "SOURCE_NATIVE_EQ_CREST",SOURCE_NATIVE_EQ_CREST;
 "SOURCE_NATIVE_EQ_CTOR_DOMAIN",SOURCE_NATIVE_EQ_CTOR_DOMAIN;
 "SOURCE_NATIVE_EQ_CONSTRUCTOR_DOMAINS",SOURCE_NATIVE_EQ_CONSTRUCTOR_DOMAINS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NATIVE EQ CTOR DOMAIN VERIFIED] %s\n%!" name)source_native_eq_ctor_domain_theorems;;
