(* The concrete Eq datum's curried former is the existing native eqVal. *)
open Con_leche;;

open Source_native_eq_datum;;
open Source_native_eq_carrier;;
open Source_stored_lfp_former;;
open Source_stored_lfp_data;;
open Source_hole_values;;
open Source_hole_spines;;
open Source_native_eq_signature;;
let SOURCE_NATIVE_EQ_NAMED_FORMER = prove
 (`!S cval env phi. SetTheory S ==>
   source_lfpNamedFormer S(source_nativeEqDatum S cval env)0 phi=eqVal S phi`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_LFP_NAMED_FORMER;SOURCE_NATIVE_EQ_DATUM_RAW;SOURCE_NATIVE_EQ_DATUM_LEVEL;
   SOURCE_HOLE_FAMILY;SOURCE_CONS_VALUES;interp;vpush;LEVEL_EVAL;ONE;eqVal] THEN
  MATCH_MP_TAC ST_LAMV_CONGR THEN X_GEN_TAC `A:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ST_LAMV_CONGR THEN X_GEN_TAC `a:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ST_LAMV_CONGR THEN X_GEN_TAC `b:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `vpush a(vpush A(\i:num. st_empty S))`;`b:V`]SOURCE_NATIVE_EQ_CARRIER_VALUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[vpush;ONE] THEN MATCH_MP_TAC SOURCE_NATIVE_EQ_PARAMETER_SAT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[vpush;ONE]]);;
let SOURCE_NATIVE_EQ_FORMER_VALUES = prove
 (`!S cval env out nextval. SetTheory S /\ Env_find out eqName=SOME eqCI /\
   (!phi. nextval eqName phi=eqVal S phi) ==>
   source_lfpFormerValues S(source_nativeEqDatum S cval env)out nextval`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_LFP_FORMER_VALUES;SOURCE_NATIVE_EQ_DATUM_RAW;SOURCE_NATIVE_EQ_NTH_SINGLETON] THEN
  MAP_EVERY X_GEN_TAC[`m:num`;`n:kname`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC[`MK_constant_val eqName[uParamName]eqType`;
    `MK_ind_caps F NAnon 0 0 F 0 T(SOME[])[eqName]2[eqReflName]`] THEN
  ASM_SIMP_TAC[GSYM eqCI;cv_name;SOURCE_NATIVE_EQ_NAMED_FORMER]);;
let source_native_eq_value_theorems=[
 "SOURCE_NATIVE_EQ_NAMED_FORMER",SOURCE_NATIVE_EQ_NAMED_FORMER;
 "SOURCE_NATIVE_EQ_FORMER_VALUES",SOURCE_NATIVE_EQ_FORMER_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NATIVE EQ VALUE VERIFIED] %s\n%!" name)source_native_eq_value_theorems;;
