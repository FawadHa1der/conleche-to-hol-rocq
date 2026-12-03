(* Full constructor-domain certificates and actual residual indices commute
   with depth renaming. Substitution preserves the recursively queried frame. *)
open Con_leche;;
open Source_iota;;
open Source_shift_calls;;
open Source_shift_spine;;
open Source_shift_reduction;;
let SOURCE_PI_RESIDUAL_FRAME = prove
 (`!xs ty d out. source_frame d ty /\ ALL(source_frame d)xs /\ source_piResidual xs ty=SOME out ==> source_frame d out`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_PI_RESIDUAL;injectivity "option"] THEN MESON_TAC[];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `ty:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PI_RESIDUAL;distinctness "option";ALL;SOURCE_FRAME_PI_PARTS] THEN
  ASM_MESON_TAC[SOURCE_FRAME_INSTANTIATE]);;
let SOURCE_DEPTH_IOTA_CERTIFICATES = prove
 (`!xs env r p d ty. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\
   source_frame d ty /\ ALL(source_frame d)xs ==>
   source_iotaCertsFull(MAP(source_depthShift p)xs)r env(SUC d)(source_depthShift p ty)=source_iotaCertsFull xs r env d ty`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[MAP;SOURCE_IOTA_CERTS_FULL];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `ty:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;MAP;SOURCE_IOTA_CERTS_FULL;ALL] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  REWRITE_TAC[SOURCE_FRAME_PI_PARTS] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `ta:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `source_frame d ta` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES];ALL_TAC] THEN
  SUBGOAL_THEN `source_call_defeq r env(SUC d)(source_depthShift p ta)(source_depthShift p a0)=source_call_defeq r env d ta a0`
   SUBST1_TAC THENL [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_BINARY_SHIFT];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_EQUAL THEN X_GEN_TAC `ok:bool` THEN DISCH_TAC THEN BETA_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[GSYM SOURCE_DEPTH_SHIFT_INST] THEN
  ASM_MESON_TAC[SOURCE_FRAME_INSTANTIATE]);;
let SOURCE_DEPTH_IOTA_INDICES = prove
 (`!env r p d mI rP cnP ty xs idx. source_callsShift env r /\ p<=d /\ source_frame d ty /\
   ALL(source_frame d)xs /\ ALL(source_frame d)idx ==>
   source_iotaIndexOk r env(SUC d)mI rP cnP(source_depthShift p ty)(MAP(source_depthShift p)xs)(MAP(source_depthShift p)idx)=
   source_iotaIndexOk r env d mI rP cnP ty xs idx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_IOTA_INDEX_OK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_PI_RESIDUAL] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `res:kexpr` ASSUME_TAC)(ISPEC `source_piResidual xs ty`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_OPTION_MAP;SOURCE_DEPTH_SHIFT_ARGS;GSYM RULE_MAP_DROP] THEN
  MATCH_MP_TAC SOURCE_DEPTH_DEFEQ_LIST THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_PI_RESIDUAL_FRAME;SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP;RULE_ALL_TAKE_DROP]);;
let SOURCE_DEPTH_FIRE_COMPARANDS = prove
 (`!rl lps us ctorLps xs rP p.
   (!ls pins. rr_fire rl=FireNested ls pins ==> ALL(\pin. source_fvarRange pin=0)pins) ==>
   source_recFireComparands rl lps us ctorLps(MAP(source_depthShift p)xs)rP=
    (FST(source_recFireComparands rl lps us ctorLps xs rP),
     MAP(source_depthShift p)(SND(source_recFireComparands rl lps us ctorLps xs rP)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_REC_FIRE_COMPARANDS] THEN
  STRUCT_CASES_THEN SUBST_ALL_TAC(ISPEC `rr_fire rl`(cases "rec_fire")) THEN REWRITE_TAC[FST;SND;RULE_MAP_TAKE] THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM MAP_o;o_DEF] THEN MATCH_MP_TAC MAP_EQ THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `pin:kexpr` THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_INST_SPINE;SOURCE_DEPTH_SHIFT_LEVELS;RULE_MAP_TAKE] THEN
  SUBGOAL_THEN `source_depthShift p pin=pin` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_DEPTH_SHIFT_SELF THEN ASM_MESON_TAC[ALL_MEM;LE_0];REFL_TAC]);;
let source_shift_iota_lists_theorems = [
 "SOURCE_PI_RESIDUAL_FRAME",SOURCE_PI_RESIDUAL_FRAME;
 "SOURCE_DEPTH_IOTA_CERTIFICATES",SOURCE_DEPTH_IOTA_CERTIFICATES;
 "SOURCE_DEPTH_IOTA_INDICES",SOURCE_DEPTH_IOTA_INDICES;
 "SOURCE_DEPTH_FIRE_COMPARANDS",SOURCE_DEPTH_FIRE_COMPARANDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT IOTA LISTS VERIFIED] %s\n%!" name)source_shift_iota_lists_theorems;;
