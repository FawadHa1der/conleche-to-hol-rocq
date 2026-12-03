(* Actual structure eta and unit certificates under annotated depth changes.
   Their parameter, universe, reserved-name and field-table gates are retained. *)
open Con_leche;;
open Source_certificates;;
open Source_shift_spine;;
open Source_shift_calls;;
let SOURCE_DEPTH_NEUTRAL = prove
 (`!e p. source_neutral(source_depthShift p e) <=> source_neutral e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_NEUTRAL] THEN REPEAT STRIP_TAC THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_NEUTRAL]) THEN ASM_REWRITE_TAC[]);;
let SOURCE_DEPTH_ETA_CTOR_SHAPE = prove
 (`!env e p. source_etaCtorShape env(source_depthShift p e) <=> source_etaCtorShape env e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ETA_CTOR_SHAPE;SOURCE_DEPTH_SHIFT_HEAD;SOURCE_DEPTH_SHIFT_ARGS;LENGTH_MAP] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn e`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_DEPTH_SHIFT] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[]));;
let SOURCE_DEPTH_PROJECTIONS = prove
 (`!sn b xs p. MAP(\j. EProj sn j(source_depthShift p b))xs=
   MAP(source_depthShift p)(MAP(\j. EProj sn j b)xs)`,
  REWRITE_TAC[GSYM MAP_o;o_DEF;SOURCE_DEPTH_SHIFT]);;
let SOURCE_PROJECTIONS_FRAME = prove
 (`!d sn b xs. source_frame d b ==> ALL(source_frame d)(MAP(\j. EProj sn j b)xs)`,
  REWRITE_TAC[ALL_MAP;GSYM ALL_MEM;o_DEF;SOURCE_FRAME_PROJ] THEN MESON_TAC[]);;
let SOURCE_DEPTH_STRUCT_ETA_WITH = prove
 (`!env r p d a b w. source_callsShift env r /\ p<=d /\ source_frame d a /\ source_frame d b /\ source_frame d w ==>
   source_structEtaCertWith r env(SUC d)(source_depthShift p a)(source_depthShift p b)(source_depthShift p w)=
   source_structEtaCertWith r env d a b w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_frame d)(getAppArgs a) /\ ALL(source_frame d)(getAppArgs w)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_STRUCT_ETA_WITH;SOURCE_DEPTH_SHIFT_HEAD;SOURCE_DEPTH_SHIFT_ARGS;LENGTH_MAP] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn a`(cases "kexpr")) THEN STRUCT_CASES_TAC(ISPEC `getAppFn w`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REPEAT(source_reader_match_case_tac THEN REWRITE_TAC[]) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[GSYM RULE_MAP_TAKE;GSYM RULE_MAP_DROP;SOURCE_DEPTH_PROJECTIONS] THEN
  ASM_SIMP_TAC[SOURCE_DEPTH_DEFEQ_LIST;RULE_ALL_TAKE_DROP;SOURCE_PROJECTIONS_FRAME]);;
let SOURCE_DEPTH_STRUCT_ETA = prove
 (`!env r p d a b. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d a /\ source_frame d b ==>
   source_structEtaCert r env(SUC d)(source_depthShift p a)(source_depthShift p b)=source_structEtaCert r env d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_STRUCT_ETA_CERT;SOURCE_DEPTH_ETA_CTOR_SHAPE] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `tb:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `source_frame d tb` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `w:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC SOURCE_DEPTH_STRUCT_ETA_WITH THEN ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES]);;
let source_shift_structure_theorems = [
 "SOURCE_DEPTH_NEUTRAL",SOURCE_DEPTH_NEUTRAL;
 "SOURCE_DEPTH_ETA_CTOR_SHAPE",SOURCE_DEPTH_ETA_CTOR_SHAPE;
 "SOURCE_DEPTH_PROJECTIONS",SOURCE_DEPTH_PROJECTIONS;
 "SOURCE_PROJECTIONS_FRAME",SOURCE_PROJECTIONS_FRAME;
 "SOURCE_DEPTH_STRUCT_ETA_WITH",SOURCE_DEPTH_STRUCT_ETA_WITH;
 "SOURCE_DEPTH_STRUCT_ETA",SOURCE_DEPTH_STRUCT_ETA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT STRUCTURE VERIFIED] %s\n%!" name)source_shift_structure_theorems;;
