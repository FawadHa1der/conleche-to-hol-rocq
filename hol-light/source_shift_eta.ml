(* Lambda eta's actual opened-body check, including its verified inference
   and body-type comparison, under annotated source depth renaming. *)
open Con_leche;;
open Source_eta;;
open Source_shift_structure;;
open Source_shift_infer_guards;;
let SOURCE_ETA_OPENED = new_definition
 `source_etaOpened mode r env d A body b B =
   source_bind(source_call_defeq r env(SUC d)(source_inst1(EFVar d A)0 body)(EApp b(EFVar d A)))(\eb.
    if eb then if source_verifiedChecks mode then
     source_bind(source_call_infer r env(SUC d)(source_inst1(EFVar d A)0 body))
      (\bt. source_call_defeq r env(SUC d)bt(source_inst1(EFVar d A)0 B))
    else INR T else INR F)`;;
let SOURCE_ETA_OPENED_REFERENCE = prove
 (`!mode r env d A body b. source_etaCert mode r env d A body b=
   if source_neutral b then source_bind(source_call_inferio r env d b)(\tb.
    source_bind(source_call_whnf r env d tb)(\w. match w with
     EForall D B -> source_bind(source_call_defeq r env d D A)(\ok.
      if ok then source_etaOpened mode r env d A body b B else INR F)
     | _ -> INR F)) else INR F`,
  REWRITE_TAC[SOURCE_ETA_CERT;SOURCE_ETA_OPENED]);;
let SOURCE_ETA_OPENED_FRAMES = prove
 (`!d A body b B. source_frame d(ELam A body) /\ source_frame d(ELam A B) /\ source_frame d b ==>
   source_frame d A /\ source_frame(SUC d)(source_inst1(EFVar d A)0 body) /\
   source_frame(SUC d)(source_inst1(EFVar d A)0 B) /\ source_frame(SUC d)(EApp b(EFVar d A))`,
  REWRITE_TAC[SOURCE_FRAME_LAM;SOURCE_FRAME_APP] THEN
  MESON_TAC[SOURCE_FRAME_OPEN;SOURCE_FRAME_WEAKEN;SOURCE_FRAME_NEW]);;
let SOURCE_DEPTH_ETA_OPENED = prove
 (`!env r mode p d A body b B. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\
   source_frame d(ELam A body) /\ source_frame d(ELam A B) /\ source_frame d b ==>
   source_etaOpened mode r env(SUC d)(source_depthShift p A)(source_depthShift p body)(source_depthShift p b)(source_depthShift p B)=
   source_etaOpened mode r env d A body b B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `p<=SUC d` ASSUME_TAC THENL [ASM_MESON_TAC[LE;LE_TRANS];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d A /\ source_frame(SUC d)(source_inst1(EFVar d A)0 body) /\
   source_frame(SUC d)(source_inst1(EFVar d A)0 B) /\ source_frame(SUC d)(EApp b(EFVar d A))`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ETA_OPENED_FRAMES];ALL_TAC] THEN
  SUBGOAL_THEN `EApp(source_depthShift p b)(EFVar(SUC d)(source_depthShift p A))=source_depthShift p(EApp b(EFVar d A))`
   ASSUME_TAC THENL [ASM_REWRITE_TAC[SOURCE_DEPTH_SHIFT];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_ETA_OPENED] THEN ASM_SIMP_TAC[GSYM SOURCE_DEPTH_OPENING] THEN
  SUBGOAL_THEN `source_call_defeq r env(SUC(SUC d))(source_depthShift p(source_inst1(EFVar d A)0 body))
    (source_depthShift p(EApp b(EFVar d A)))=source_call_defeq r env(SUC d)(source_inst1(EFVar d A)0 body)(EApp b(EFVar d A))`
   SUBST1_TAC THENL [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_BINARY_SHIFT];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_EQUAL THEN X_GEN_TAC `eb:bool` THEN DISCH_TAC THEN BETA_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `bt:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_BINARY_SHIFT;SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES]);;
let SOURCE_DEPTH_ETA_CERT = prove
 (`!env r mode p d A body b. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\
   source_frame d(ELam A body) /\ source_frame d b ==>
   source_etaCert mode r env(SUC d)(source_depthShift p A)(source_depthShift p body)(source_depthShift p b)=
   source_etaCert mode r env d A body b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_ETA_OPENED_REFERENCE;SOURCE_DEPTH_NEUTRAL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `tb:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `source_frame d tb` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `w:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `source_frame d w` MP_TAC THENL [ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `w:kexpr`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_DEPTH_SHIFT] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d A /\ source_frame d a0 /\ source_frame d(ELam A a1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_LAM;SOURCE_FRAME_PI_PARTS];ALL_TAC] THEN
  SUBGOAL_THEN `source_call_defeq r env(SUC d)(source_depthShift p a0)(source_depthShift p A)=source_call_defeq r env d a0 A`
   SUBST1_TAC THENL [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_BINARY_SHIFT];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_EQUAL THEN X_GEN_TAC `ok:bool` THEN DISCH_TAC THEN BETA_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_DEPTH_ETA_OPENED THEN ASM_REWRITE_TAC[]);;
let source_shift_eta_theorems = [
 "SOURCE_ETA_OPENED_REFERENCE",SOURCE_ETA_OPENED_REFERENCE;
 "SOURCE_ETA_OPENED_FRAMES",SOURCE_ETA_OPENED_FRAMES;
 "SOURCE_DEPTH_ETA_OPENED",SOURCE_DEPTH_ETA_OPENED;
 "SOURCE_DEPTH_ETA_CERT",SOURCE_DEPTH_ETA_CERT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT ETA VERIFIED] %s\n%!" name)source_shift_eta_theorems;;
