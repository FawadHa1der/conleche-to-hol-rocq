(* Finite constructor collection supplies the actual raw joint support
   required by the stored least fixed point. Each reached row contributes
   its own bound; arbitrary choices outside the stored rows are unused. *)
open Con_leche;;
open Source_stored_finite_support;;
open Source_stored_row_support;;
open Source_parameter_bound_transport;;
let SOURCE_LFP_FINITE_SUPPORT_COLLECT = prove
 (`!S D phi key grp q valid rel np d. SetTheory S /\
   (!m j. m<source_lfpMembers D /\ j<LENGTH(source_lfpFields D m) ==>
    ?A. (!rho. source_smallAt S(source_lfpLevel D phi)(A rho)) /\ source_parameterBound np d A /\
     source_lfpRowSupport S D phi key grp q valid rel m j(\rho X. A rho)) ==>
   ?bound. (!rho. source_smallAt S(source_lfpLevel D phi)(bound rho)) /\ source_parameterBound np d bound /\
    source_lfpRawJointSupport S D phi key grp q valid rel bound`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?B:num->num->(num->V)->V. !m j. m<source_lfpMembers D /\ j<LENGTH(source_lfpFields D m) ==>
    (!rho. source_smallAt S(source_lfpLevel D phi)(B m j rho)) /\ source_parameterBound np d(B m j) /\
     source_lfpRowSupport S D phi key grp q valid rel m j(\rho X. B m j rho)`
    (X_CHOOSE_THEN `B:num->num->(num->V)->V` ASSUME_TAC) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN MAP_EVERY X_GEN_TAC[`m:num`;`j:num`] THEN
    ASM_CASES_TAC `m<source_lfpMembers D /\ j<LENGTH(source_lfpFields D m)` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `source_lfpFiniteSupportBound S D B` THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_FINITE_SUPPORT_SMALL THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_LFP_FINITE_SUPPORT_PARAMETER_BOUND THEN ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_LFP_FINITE_SUPPORT_RAW THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
let SOURCE_LFP_FRAME_SUPPORT_COLLECT = prove
 (`!S D phi key grp q valid rel np d. SetTheory S /\ np<=d /\
   (!m j. m<source_lfpMembers D /\ j<LENGTH(source_lfpFields D m) ==>
    ?B. (!rho. source_smallAt S(source_lfpLevel D phi)(B rho)) /\ source_parameterBound np(d+LENGTH grp)B /\
     source_lfpRowSupport S D phi key grp q valid rel m j(\rho X. B(source_lfpGroupFrame S D phi key grp rho X))) ==>
   ?bound. (!rho. source_smallAt S(source_lfpLevel D phi)(bound rho)) /\ source_parameterBound np d bound /\
    source_lfpRawJointSupport S D phi key grp q valid rel bound`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_LFP_FINITE_SUPPORT_COLLECT THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC[`m:num`;`j:num`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`m:num`;`j:num`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:(num->V)->V` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC SOURCE_LFP_ROW_SUPPORT_FROM_FRAME THEN EXISTS_TAC `B:(num->V)->V` THEN ASM_REWRITE_TAC[]);;
let source_stored_frame_support_collect_theorems=[
 "SOURCE_LFP_FINITE_SUPPORT_COLLECT",SOURCE_LFP_FINITE_SUPPORT_COLLECT;
 "SOURCE_LFP_FRAME_SUPPORT_COLLECT",SOURCE_LFP_FRAME_SUPPORT_COLLECT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED FRAME SUPPORT COLLECT VERIFIED] %s\n%!" name)source_stored_frame_support_collect_theorems;;
