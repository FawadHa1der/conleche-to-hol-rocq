(* Complete source major preparation: raw rescue, K priority and exact
   normalization/literal fallback. These helpers are definitionally identified
   with source_prepareMajor and introduce no additional runtime checks. *)
open Con_leche;;
open Source_major;;
open Source_shift_major_conversion;;
open Source_shift_major_literal;;
let SOURCE_MAJOR_RAW = new_definition
 `source_majorRaw mode r env d c rules major = if source_isStrLit major then INR major else source_majorToCtor mode r env d c rules major`;;
let SOURCE_MAJOR_FALLBACK = new_definition
 `source_majorFallback mode r env d c rules major = source_bind(source_call_whnf r env d major)(\m0.
   source_bind(source_litMajorToCtor r env d m0)(\m1. source_majorToCtor mode r env d c rules m1))`;;
let SOURCE_PREPARE_MAJOR_FACTORED = prove
 (`!mode r env d c rules major. source_prepareMajor mode r env d c rules major =
   if source_recRuleK rules then source_bind(source_majorToCtor mode r env d c rules major)(\mk.
     if source_isCtorApp env mk then source_litMajorToCtor r env d mk else INR mk)
   else source_bind(source_majorRaw mode r env d c rules major)(\me.
     if source_isCtorApp env me then INR me else source_majorFallback mode r env d c rules me)`,
  REWRITE_TAC[SOURCE_PREPARE_MAJOR;SOURCE_MAJOR_RAW;SOURCE_MAJOR_FALLBACK]);;
let SOURCE_MAJOR_RAW_FRAME = prove
 (`!mode r env d c rules major v. source_frame d major /\ source_majorRaw mode r env d c rules major=INR v ==> source_frame d v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_MAJOR_RAW] THEN COND_CASES_TAC THEN
  ASM_MESON_TAC[SOURCE_MAJOR_CONVERSION_FRAME;injectivity "sum"]);;
let SOURCE_DEPTH_MAJOR_RAW = prove
 (`!env r mode p d c rules major. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d major ==>
   source_majorRaw mode r env(SUC d)c rules(source_depthShift p major)=
   source_depthMap(source_depthShift p)(source_majorRaw mode r env d c rules major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_MAJOR_RAW;SOURCE_DEPTH_IS_STRING] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[SOURCE_DEPTH_MAP;SOURCE_DEPTH_MAJOR_CONVERSION]);;
let SOURCE_MAJOR_FALLBACK_FRAME = prove
 (`!env r mode d c rules major v. source_callsFrames env r /\ source_frame d major /\
   source_majorFallback mode r env d c rules major=INR v ==> source_frame d v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_MAJOR_FALLBACK;SOURCE_BIND_SUCCESS] THEN
  MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES;SOURCE_MAJOR_LITERAL_FRAME;SOURCE_MAJOR_CONVERSION_FRAME]);;
let SOURCE_DEPTH_MAJOR_FALLBACK = prove
 (`!env r mode p d c rules major. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d major ==>
   source_majorFallback mode r env(SUC d)c rules(source_depthShift p major)=
   source_depthMap(source_depthShift p)(source_majorFallback mode r env d c rules major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_MAJOR_FALLBACK] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `m0:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `source_frame d m0` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_DEPTH_MAJOR_LITERAL THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `m1:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC SOURCE_DEPTH_MAJOR_CONVERSION THEN ASM_MESON_TAC[SOURCE_MAJOR_LITERAL_FRAME]);;
let SOURCE_PREPARE_MAJOR_FRAME = prove
 (`!env r mode d c rules major v. source_callsFrames env r /\ source_frame d major /\
   source_prepareMajor mode r env d c rules major=INR v ==> source_frame d v`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[SOURCE_PREPARE_MAJOR_FACTORED] THEN COND_CASES_TAC THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `mid:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN `source_frame d mid` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_MAJOR_CONVERSION_FRAME];ALL_TAC;
    ASM_MESON_TAC[SOURCE_MAJOR_RAW_FRAME];ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum"] THEN
  ASM_MESON_TAC[SOURCE_MAJOR_LITERAL_FRAME;SOURCE_MAJOR_FALLBACK_FRAME]);;
let SOURCE_DEPTH_PREPARE_MAJOR = prove
 (`!env r mode p d c rules major. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d major ==>
   source_prepareMajor mode r env(SUC d)c rules(source_depthShift p major)=
   source_depthMap(source_depthShift p)(source_prepareMajor mode r env d c rules major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_PREPARE_MAJOR_FACTORED] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_DEPTH_MAJOR_CONVERSION THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `mk:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
    REWRITE_TAC[SOURCE_DEPTH_CTOR_APP] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP] THEN
    MATCH_MP_TAC SOURCE_DEPTH_MAJOR_LITERAL THEN ASM_MESON_TAC[SOURCE_MAJOR_CONVERSION_FRAME];
    MATCH_MP_TAC SOURCE_DEPTH_MAJOR_RAW THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `me:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
    REWRITE_TAC[SOURCE_DEPTH_CTOR_APP] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP] THEN
    MATCH_MP_TAC SOURCE_DEPTH_MAJOR_FALLBACK THEN ASM_MESON_TAC[SOURCE_MAJOR_RAW_FRAME]]);;
let source_shift_major_preparation_theorems=[
 "SOURCE_PREPARE_MAJOR_FACTORED",SOURCE_PREPARE_MAJOR_FACTORED;
 "SOURCE_MAJOR_RAW_FRAME",SOURCE_MAJOR_RAW_FRAME;
 "SOURCE_DEPTH_MAJOR_RAW",SOURCE_DEPTH_MAJOR_RAW;
 "SOURCE_MAJOR_FALLBACK_FRAME",SOURCE_MAJOR_FALLBACK_FRAME;
 "SOURCE_DEPTH_MAJOR_FALLBACK",SOURCE_DEPTH_MAJOR_FALLBACK;
 "SOURCE_PREPARE_MAJOR_FRAME",SOURCE_PREPARE_MAJOR_FRAME;
 "SOURCE_DEPTH_PREPARE_MAJOR",SOURCE_DEPTH_PREPARE_MAJOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT MAJOR PREPARATION VERIFIED] %s\n%!" name)source_shift_major_preparation_theorems;;
