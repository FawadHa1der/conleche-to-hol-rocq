(* The native Eq datum has a constant proof-valued constructor operator.
   Its empty support proves the full stored least-fixed-point core. *)
open Con_leche;;
open Source_nest_context;;
open Source_stored_lfp_data;;
open Source_recursive_fields;;

open Source_native_eq_datum;;
open Source_stored_lfp_access;;
open Source_ctor_operator;;
open Source_ctor_sums;;
open Source_ctor_access;;
open Source_nonrecursive_fields;;
open Source_recursive_result_reading;;
open Source_nullary_carrier;;
open Source_hole_frames;;
let SOURCE_NATIVE_EQ_FIBRE = prove
 (`!S cval env phi params. SetTheory S ==>
   source_lfpFibre S(source_nativeEqDatum S cval env)phi params`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_LFP_FIBRE] THEN
  X_GEN_TAC `X:num->V` THEN DISCH_TAC THEN MAP_EVERY X_GEN_TAC[`m:num`;`idx:V`;`x:V`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_NATIVE_EQ_DATUM_OPERATOR;SOURCE_OPERATOR_FIBRE;SOURCE_BLOCK_FIBRE_MEMBERS] THEN
  REWRITE_TAC[SOURCE_LFP_FIT;SOURCE_CTOR_FITS_AT;SOURCE_NATIVE_EQ_DATUM;
   SOURCE_LFP_FIELDS;SOURCE_LFP_RESULTS;SOURCE_LFP_FROZENVALUES;SOURCE_LFP_FROZENENV;
   SOURCE_LFP_INDEXLEVEL;SOURCE_LFP_INJECTION;SOURCE_INJECTION] THEN MESON_TAC[]);;
let SOURCE_NATIVE_EQ_ACCESSIBLE = prove
 (`!S cval env phi params. SetTheory S ==>
   source_lfpAccessible S(source_nativeEqDatum S cval env)phi params`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_LFP_ACCESSIBLE;SOURCE_NATIVE_EQ_DATUM_FRAME] THEN
  REWRITE_TAC[SOURCE_NATIVE_EQ_DATUM;SOURCE_LFP_LEVEL;SOURCE_LFP_SORT;LEVEL_EVAL;SOURCE_LFP_WIDTH;
   SOURCE_LFP_FROZENVALUES;SOURCE_LFP_FROZENENV;SOURCE_LFP_INDEX_SPACE;SOURCE_LFP_INDEXLEVEL;
   SOURCE_LFP_INDICES;SOURCE_LFP_FIELDS;SOURCE_LFP_RESULTS] THEN
  EXISTS_TAC `st_empty S` THEN REWRITE_TAC[SOURCE_SMALL_AT] THEN
  MATCH_MP_TAC SOURCE_NO_HOLES_FIT_ACC THEN EXISTS_TAC `\i:num. i<1` THEN
  ASM_REWRITE_TAC[SOURCE_CANDIDATE_FRAME_OFF] THEN
  MAP_EVERY X_GEN_TAC[`m:num`;`j:num`;`fs:kexpr list`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `j=0 /\ (fs:kexpr list)=[]` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`j:num`;`fs:kexpr list`]SOURCE_NULLARY_FIELDS_INDEX) THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[SOURCE_TELE_NO_HOLES;SOURCE_AFTER_HOLES;SOURCE_GET_DEFAULT;LENGTH;EL;HD;ALL;
     SOURCE_NO_HOLES;ONE;LT_REFL;LT_0]]);;
let SOURCE_NATIVE_EQ_CORE = prove
 (`!S cval env. SetTheory S ==> source_lfpCore S(source_nativeEqDatum S cval env)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_LFP_CORE] THEN
  MAP_EVERY X_GEN_TAC[`phi:kname->num`;`params:num->V`] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_NATIVE_EQ_DATUM_OPERATOR;CONJUNCT1(SPEC_ALL SOURCE_NATIVE_EQ_DATUM_LEVEL)] THEN
    MATCH_MP_TAC SOURCE_OPERATOR_MAPS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_NATIVE_EQ_ACCESSIBLE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_NATIVE_EQ_FIBRE THEN ASM_REWRITE_TAC[]]);;
let source_native_eq_core_theorems=[
 "SOURCE_NATIVE_EQ_FIBRE",SOURCE_NATIVE_EQ_FIBRE;
 "SOURCE_NATIVE_EQ_ACCESSIBLE",SOURCE_NATIVE_EQ_ACCESSIBLE;
 "SOURCE_NATIVE_EQ_CORE",SOURCE_NATIVE_EQ_CORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NATIVE EQ CORE VERIFIED] %s\n%!" name)source_native_eq_core_theorems;;
