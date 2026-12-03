(* Monotonicity in the core fuel, with the source positivity-walk fuel
   fixed. The recursive helper premise is discharged by that walk's
   induction; the final theorem has no monotonicity callback premise. *)
open Con_leche;;
open Source_actual_cached_former_batch;;
open Source_fuel_run_composition;;
open Source_cached_memo_lanes;;
open Source_nest_fields;;
open Source_nest_frames;;
open Source_nest_walk;;
open Source_inference;;
open Source_lambda;;
let SOURCE_NEST_FIELDS_CORE_MONOTONE = prove
 (`!n rec prog base j cur nest.
   (!pg dep kb e st.source_fuelMonotone(\f.rec f pg dep kb e st)) ==>
   source_fuelMonotone(\f.source_nestFields(rec f)prog base n j cur nest)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_FIELDS;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_NEST_FIELDS] THEN
  STRUCT_CASES_TAC(ISPEC `cur:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_FUEL_MONOTONE_CONSTANT] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  ASM_SIMP_TAC[SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_NEST_CTORS_CORE_MONOTONE = prove
 (`!cs mode env ctx rec prog hi us ds names holes nest.
   (!crest pg dep kb e st.source_fuelMonotone(\f.rec f crest pg dep kb e st)) ==>
   source_fuelMonotone(\f.source_nestCtors ctx(source_pureKnot mode f)env(rec f)
    prog hi us ds names holes cs nest)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_CTORS;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_NEST_CTORS] THEN
  source_actual_constant_fuel_bind_tac THEN source_actual_constant_fuel_bind_tac THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN CONJ_TAC THENL
   [MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];ALL_TAC] THEN
  GEN_TAC THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_KNOT_SORT_FAMILY_MONOTONE] THEN GEN_TAC THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_FIELDS_CORE_MONOTONE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  source_actual_constant_fuel_bind_tac THEN source_actual_constant_fuel_bind_tac THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  ASM_SIMP_TAC[SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_NEST_FRAME_CORE_MONOTONE = prove
 (`!mode env ctx rec prog hi us ds np grp nest.
   (!pg dep kb e st.source_fuelMonotone(\f.rec f pg dep kb e st)) ==>
   source_fuelMonotone(\f.source_nestFrame ctx(source_pureKnot mode f)env(rec f)
    prog hi us ds np grp nest)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_NEST_FRAME] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN CONJ_TAC THENL
   [MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN source_actual_constant_fuel_bind_tac THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_CTORS_CORE_MONOTONE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE]]);;
let SOURCE_NEST_CONT_NEW_CORE_MONOTONE = prove
 (`!mode env ctx rec prog kb n us ds np cty nest.
   (!pg dep k e st.source_fuelMonotone(\f.rec f pg dep k e st)) ==>
   source_fuelMonotone(\f.source_nestContNew ctx(source_pureKnot mode f)env(rec f)
    prog kb n us ds np cty nest)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_NEST_CONT_NEW;LET_DEF;LET_END_DEF] THEN
  source_actual_constant_fuel_bind_tac THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_FRAME_CORE_MONOTONE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE]]);;
let SOURCE_NEST_CONT_KEY_CORE_MONOTONE = prove
 (`!mode env ctx rec prog kb n us ds np cty nest.
   (!pg dep k e st.source_fuelMonotone(\f.rec f pg dep k e st)) ==>
   source_fuelMonotone(\f.source_nestContKey ctx(source_pureKnot mode f)env(rec f)
    prog kb n us ds np cty nest)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_NEST_CONT_KEY] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_CONSTANT]) THEN
  MATCH_MP_TAC SOURCE_NEST_CONT_NEW_CORE_MONOTONE THEN ASM_REWRITE_TAC[]);;
let SOURCE_NEST_CONT_CORE_MONOTONE = prove
 (`!mode env ctx rec prog kb n us args nest.
   (!pg dep k e st.source_fuelMonotone(\f.rec f pg dep k e st)) ==>
   source_fuelMonotone(\f.source_nestCont ctx(source_pureKnot mode f)env(rec f)prog kb n us args nest)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_NEST_CONT] THEN
  source_actual_constant_fuel_bind_tac THEN source_actual_constant_fuel_bind_tac THEN
  source_actual_constant_fuel_bind_tac THEN source_actual_constant_fuel_bind_tac THEN
  source_actual_constant_fuel_bind_tac THEN source_actual_constant_fuel_bind_tac THEN
  MATCH_MP_TAC SOURCE_NEST_CONT_KEY_CORE_MONOTONE THEN ASM_REWRITE_TAC[]);;
let SOURCE_ORIGINAL_NEST_POS_CORE_MONOTONE = prove
 (`!walkFuel mode env ctx prog dep kb e nest.source_fuelMonotone
   (\f.source_nestPos(source_pureKnot mode f)env ctx walkFuel prog dep kb e nest)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_POS;SOURCE_FUEL_MONOTONE_CONSTANT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_POS;LET_DEF;LET_END_DEF] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN CONJ_TAC THENL
   [MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];ALL_TAC] THEN
  X_GEN_TAC `w:kexpr` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE] THEN
  STRUCT_CASES_TAC(ISPEC `w:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THENL
   [ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;
    source_actual_constant_fuel_bind_tac THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
    ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE];ALL_TAC;ALL_TAC;ALL_TAC] THEN
  (fun g -> let tm=find_term(fun t->try fst(dest_const(fst(strip_comb t)))="getAppFn" with Failure _->false)(snd g) in
   STRUCT_CASES_TAC(ISPEC tm(cases "kexpr"))g) THEN
  REWRITE_TAC[SOURCE_FUEL_MONOTONE_CONSTANT] THENL
   [source_actual_constant_fuel_bind_tac THEN source_actual_constant_fuel_bind_tac THEN
    REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE];
    source_actual_constant_fuel_bind_tac THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
    REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE] THEN
    MATCH_MP_TAC SOURCE_NEST_CONT_CORE_MONOTONE THEN ASM_REWRITE_TAC[]]);;
let source_actual_nest_core_monotone_theorems=[
 "SOURCE_NEST_FIELDS_CORE_MONOTONE",SOURCE_NEST_FIELDS_CORE_MONOTONE;
 "SOURCE_NEST_CTORS_CORE_MONOTONE",SOURCE_NEST_CTORS_CORE_MONOTONE;
 "SOURCE_NEST_FRAME_CORE_MONOTONE",SOURCE_NEST_FRAME_CORE_MONOTONE;
 "SOURCE_NEST_CONT_NEW_CORE_MONOTONE",SOURCE_NEST_CONT_NEW_CORE_MONOTONE;
 "SOURCE_NEST_CONT_KEY_CORE_MONOTONE",SOURCE_NEST_CONT_KEY_CORE_MONOTONE;
 "SOURCE_NEST_CONT_CORE_MONOTONE",SOURCE_NEST_CONT_CORE_MONOTONE;
 "SOURCE_ORIGINAL_NEST_POS_CORE_MONOTONE",SOURCE_ORIGINAL_NEST_POS_CORE_MONOTONE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL NEST CORE MONOTONE VERIFIED] %s\n%!" name)source_actual_nest_core_monotone_theorems;;
