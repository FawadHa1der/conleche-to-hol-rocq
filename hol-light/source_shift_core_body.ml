(* Complete source weak-head core body, with frame preservation and exact
   depth transport through beta, arbitrary-major iota, let and projection. *)
open Con_leche;;
open Source_whnf_core;;
open Source_shift_core_app;;
open Source_shift_core_projection;;
let SOURCE_CORE_APPLICATION_BODY_FRAME = prove
 (`!env r mode cheap d f a v. source_callsFrames env r /\ source_ruleRhsScoped env /\
   source_frame d(EApp f a) /\ source_whnfCoreBody mode r env cheap d(EApp f a)=INR v ==> source_frame d v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME_APP;SOURCE_WHNF_CORE_BODY;SOURCE_BIND_SUCCESS] THEN
  STRIP_TAC THEN ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES;SOURCE_CORE_APP_FRAME]);;
let SOURCE_DEPTH_CORE_APPLICATION_BODY = prove
 (`!env r mode cheap p d f a. source_callsShift env r /\ source_callsFrames env r /\ source_envScoped env /\
   source_rulesScoped env /\ source_ruleRhsScoped env /\ p<=d /\ source_frame d(EApp f a) ==>
   source_whnfCoreBody mode r env cheap(SUC d)(source_depthShift p(EApp f a))=
   source_depthMap(source_depthShift p)(source_whnfCoreBody mode r env cheap d(EApp f a))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME_APP] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_WHNF_CORE_BODY] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `w:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC SOURCE_DEPTH_CORE_APP THEN ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES]);;
let SOURCE_CORE_LET_BODY_FRAME = prove
 (`!env r mode cheap d A v body out. source_callsFrames env r /\ source_frame d(ELet A v body) /\
   source_whnfCoreBody mode r env cheap d(ELet A v body)=INR out ==> source_frame d out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME_LET_PARTS;SOURCE_WHNF_CORE_BODY] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d(source_inst1 v 0 body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_INSTANTIATE THEN ASM_REWRITE_TAC[];ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES]]);;
let SOURCE_DEPTH_CORE_LET_BODY = prove
 (`!env r mode cheap p d A v body. source_callsShift env r /\ p<=d /\ source_frame d(ELet A v body) ==>
   source_whnfCoreBody mode r env cheap(SUC d)(source_depthShift p(ELet A v body))=
   source_depthMap(source_depthShift p)(source_whnfCoreBody mode r env cheap d(ELet A v body))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME_LET_PARTS] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_WHNF_CORE_BODY;GSYM SOURCE_DEPTH_SHIFT_INST] THEN
  SUBGOAL_THEN `source_frame d(source_inst1 v 0 body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_INSTANTIATE THEN ASM_REWRITE_TAC[];ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT]]);;
let SOURCE_CORE_BODY_FRAME = prove
 (`!env r mode cheap d e v. source_callsFrames env r /\ source_ruleRhsScoped env /\ source_frame d e /\
   source_whnfCoreBody mode r env cheap d e=INR v ==> source_frame d v`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THENL
   [REWRITE_TAC[SOURCE_WHNF_CORE_BODY;SOURCE_FAIL;distinctness "sum"];
    REWRITE_TAC[SOURCE_WHNF_CORE_BODY;injectivity "sum"] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_WHNF_CORE_BODY;injectivity "sum"] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_WHNF_CORE_BODY;injectivity "sum"] THEN MESON_TAC[];
    MESON_TAC[SOURCE_CORE_APPLICATION_BODY_FRAME];
    REWRITE_TAC[SOURCE_WHNF_CORE_BODY;injectivity "sum"] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_WHNF_CORE_BODY;injectivity "sum"] THEN MESON_TAC[];
    MESON_TAC[SOURCE_CORE_LET_BODY_FRAME];
    REWRITE_TAC[SOURCE_WHNF_CORE_BODY;injectivity "sum"] THEN MESON_TAC[];
    MESON_TAC[SOURCE_CORE_PROJECTION_BODY_FRAME;SOURCE_FRAME_PROJ]]);;
let SOURCE_DEPTH_CORE_BODY = prove
 (`!env r mode cheap p d e. source_callsShift env r /\ source_callsFrames env r /\ source_envScoped env /\
   source_rulesScoped env /\ source_ruleRhsScoped env /\ p<=d /\ source_frame d e ==>
   source_whnfCoreBody mode r env cheap(SUC d)(source_depthShift p e)=
   source_depthMap(source_depthShift p)(source_whnfCoreBody mode r env cheap d e)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN STRIP_TAC THEN
  TRY(MATCH_MP_TAC SOURCE_DEPTH_CORE_APPLICATION_BODY THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY(MATCH_MP_TAC SOURCE_DEPTH_CORE_LET_BODY THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY(MATCH_MP_TAC SOURCE_DEPTH_CORE_PROJECTION_BODY THEN ASM_MESON_TAC[SOURCE_FRAME_PROJ] THEN NO_TAC) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_WHNF_CORE_BODY;SOURCE_FAIL;SOURCE_DEPTH_MAP] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_WHNF_CORE_BODY;SOURCE_DEPTH_MAP]));;
let source_shift_core_body_theorems=[
 "SOURCE_CORE_APPLICATION_BODY_FRAME",SOURCE_CORE_APPLICATION_BODY_FRAME;
 "SOURCE_DEPTH_CORE_APPLICATION_BODY",SOURCE_DEPTH_CORE_APPLICATION_BODY;
 "SOURCE_CORE_LET_BODY_FRAME",SOURCE_CORE_LET_BODY_FRAME;
 "SOURCE_DEPTH_CORE_LET_BODY",SOURCE_DEPTH_CORE_LET_BODY;
 "SOURCE_CORE_BODY_FRAME",SOURCE_CORE_BODY_FRAME;
 "SOURCE_DEPTH_CORE_BODY",SOURCE_DEPTH_CORE_BODY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT CORE BODY VERIFIED] %s\n%!" name)source_shift_core_body_theorems;;
