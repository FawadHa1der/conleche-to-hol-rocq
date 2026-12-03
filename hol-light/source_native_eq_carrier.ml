(* Native Eq's least fixed point is exactly the existing equality truth
   value at every fitting index; positive packing keeps indices explicit. *)
open Con_leche;;
open Source_ctor_sums;;
open Source_stored_injection_law;;

open Source_native_eq_datum;;
open Source_native_eq_core;;
open Source_stored_lfp_access;;
open Source_stored_lfp_data;;
open Source_ctor_access;;
open Source_ctor_return;;
open Source_field_towers;;
open Source_hole_spines;;
open Source_member_holes;;
open Source_recursive_candidate_frames;;
open Source_native_eq_signature;;
open Source_tuple_values;;
open Source_nest_context;;
open Source_guarded_towers;;
let SOURCE_NATIVE_EQ_FRAME_PARAMETER = prove
 (`!S cval env phi params X.
   source_lfpFrame S(source_nativeEqDatum S cval env)phi params X 1=params 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NATIVE_EQ_DATUM_FRAME;SOURCE_CANDIDATE_FRAME] THEN
  MP_TAC(SPECL[`source_memberHoles S cval env phi params 1(\m:num. [EBVar 1])(\m:num. 1)X`;
    `params:num->V`;`0`]SOURCE_CONS_VALUES_OUTER) THEN
  REWRITE_TAC[SOURCE_MEMBER_HOLES_LENGTH;ADD_CLAUSES]);;
let SOURCE_NATIVE_EQ_PARAMETER_SAT = prove
 (`!S cval env phi base A a.
   st_mem S A(st_typeU S(phi uParamName)) /\ st_mem S a A ==>
   source_lfpParamSat S(source_nativeEqDatum S cval env)phi(vpush a(vpush A base))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_LFP_PARAM_SAT;SOURCE_NATIVE_EQ_DATUM_RAW] THEN
  MAP_EVERY EXISTS_TAC[`base:num->V`;`[A:V;a]`] THEN
  ASM_REWRITE_TAC[SOURCE_CONS_VALUES;SOURCE_SPINE_FIT;interp;LEVEL_EVAL;vpush]);;
let SOURCE_NATIVE_EQ_INDEX_MEMBER = prove
 (`!S cval env phi params b. SetTheory S /\ st_mem S b(params 1) ==>
   st_mem S(source_tupW S 1[b])(source_lfpIndexSpace S(source_nativeEqDatum S cval env)phi params 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_LFP_INDEX_SPACE;SOURCE_NATIVE_EQ_DATUM_RAW;SOURCE_NATIVE_EQ_DATUM_LEVEL] THEN
  ASM_SIMP_TAC[SOURCE_FIELD_TOWER_MEMBERS] THEN EXISTS_TAC `[b:V]` THEN
  ASM_REWRITE_TAC[SOURCE_SPINE_FIT;interp]);;
let SOURCE_NATIVE_EQ_FIT = prove
 (`!S cval env phi params X idx j xs.
   source_lfpFit S(source_nativeEqDatum S cval env)phi params X 0 idx j xs <=>
   j=0 /\ xs=[] /\ idx=source_tupW S 1[params 0]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_FIT;SOURCE_CTOR_FITS_AT;
   SOURCE_NATIVE_EQ_DATUM_RAW;SOURCE_NATIVE_EQ_DATUM_LEVEL;SOURCE_NATIVE_EQ_NTH_SINGLETON] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `source_spineFit S cval env phi(source_lfpFrame S(source_nativeEqDatum S cval env)phi params X)fs xs` THEN
    ASM_REWRITE_TAC[SOURCE_SPINE_FIT] THEN DISCH_THEN SUBST_ALL_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `source_indexValue S cval env phi 1
      (source_consValues [](source_lfpFrame S(source_nativeEqDatum S cval env)phi params X))
      (source_getDefault [[EBVar 1]] j [])=idx` THEN
    ASM_REWRITE_TAC[SOURCE_CONS_VALUES;SOURCE_GET_DEFAULT;LENGTH;EL;HD;LT_0;
     SOURCE_INDEX_VALUE;MAP;interp;SOURCE_NATIVE_EQ_FRAME_PARAMETER] THEN MESON_TAC[];
    STRIP_TAC THEN EXISTS_TAC `[]:kexpr list` THEN
    ASM_REWRITE_TAC[SOURCE_SPINE_FIT;SOURCE_CONS_VALUES;SOURCE_GET_DEFAULT;LENGTH;EL;HD;LT_0;
     SOURCE_INDEX_VALUE;MAP;interp;SOURCE_NATIVE_EQ_FRAME_PARAMETER]]);;
let SOURCE_NATIVE_EQ_CARRIER_VALUE = prove
 (`!S cval env phi params b. SetTheory S /\
   source_lfpParamSat S(source_nativeEqDatum S cval env)phi params /\ st_mem S b(params 1) ==>
   st_app S(source_lfpCarrier S(source_nativeEqDatum S cval env)phi params 0)(source_tupW S 1[b])=
    st_eqv S(params 0)b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_mem S(source_tupW S 1[b])(source_lfpIndexSpace S(source_nativeEqDatum S cval env)phi params 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NATIVE_EQ_INDEX_MEMBER THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_tupW S 1[b]=source_tupW S 1[params 0] <=> b=params 0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_TUP_W;ONE;NOT_SUC;SOURCE_MK_TOWER;SOURCE_OPAIR_INJECTIVE];ALL_TAC] THEN
  MATCH_MP_TAC ST_EXT THEN EXISTS_TAC `S:st_ops` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:V` THEN
  MP_TAC(SPECL[`S:st_ops`;`source_nativeEqDatum S cval env`;`phi:kname->num`;`params:num->V`;
    `0`;`source_tupW S 1[b]`;`z:V`]SOURCE_LFP_CORE_CARRIER_CASE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SOURCE_NATIVE_EQ_CORE;SOURCE_NATIVE_EQ_DATUM_RAW;ONE;LT_0];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_NATIVE_EQ_FIT;
   REWRITE_RULE[SOURCE_LFP_INJECTION_LAW](SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`]SOURCE_NATIVE_EQ_DATUM_INJECTION);
   SOURCE_NATIVE_EQ_DATUM_LEVEL;SOURCE_INJECTION;st_eqv;ST_MEM_TRUTHVAL] THEN MESON_TAC[]);;
let source_native_eq_carrier_theorems=[
 "SOURCE_NATIVE_EQ_FRAME_PARAMETER",SOURCE_NATIVE_EQ_FRAME_PARAMETER;
 "SOURCE_NATIVE_EQ_PARAMETER_SAT",SOURCE_NATIVE_EQ_PARAMETER_SAT;
 "SOURCE_NATIVE_EQ_INDEX_MEMBER",SOURCE_NATIVE_EQ_INDEX_MEMBER;
 "SOURCE_NATIVE_EQ_FIT",SOURCE_NATIVE_EQ_FIT;
 "SOURCE_NATIVE_EQ_CARRIER_VALUE",SOURCE_NATIVE_EQ_CARRIER_VALUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NATIVE EQ CARRIER VERIFIED] %s\n%!" name)source_native_eq_carrier_theorems;;
