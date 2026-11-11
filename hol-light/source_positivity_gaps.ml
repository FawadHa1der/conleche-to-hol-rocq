(* The actual positivity walk preserves a missing hole through its Pi
   recursion as well as weak-head normalization and container branches. *)
open Con_leche;;
open Source_gap_operations;;
open Source_accepted_gaps;;
let SOURCE_NEST_POS_GAP = prove
 (`!fuel r env ctx prog dep kb e st q p. source_callsShift env r /\ source_callsFrames env r /\
   source_frame dep e /\ p<dep /\ source_depthGap p e /\
   source_nestPos r env ctx fuel prog dep kb e st=INR q ==> source_depthGap p(FST(SND q))`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_NEST_POS;SOURCE_FAIL;distinctness "sum"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `dep:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`]
     SOURCE_NEST_POS_OUTPUT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:kexpr` STRIP_ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[];ASM_MESON_TAC[SOURCE_CALLS_WHNF_GAP];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame dep(EForall A B) /\ source_depthGap p(EForall A B)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_WHNF_GAP;SOURCE_STRUCTURAL_WHNF_FRAMES;SOURCE_WHNF_FRAMES];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame(SUC dep)(source_inst1(EFVar dep A)0 B) /\
    source_depthGap p(source_inst1(EFVar dep A)0 B)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_GAP_OPEN;SOURCE_FRAME_OPEN;SOURCE_FRAME_PI_PARTS];ALL_TAC] THEN
  SUBGOAL_THEN `source_depthGap p(FST(SND(qr:source_nest_kind#(kexpr#source_nest_state))))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
      `SUC dep`;`SUC kb`;`source_inst1(EFVar dep A)0 B`;`st:source_nest_state`;
      `qr:source_nest_kind#(kexpr#source_nest_state)`;`p:num`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[LT_SUC_LE;LT_IMP_LE];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_DEPTH_GAP] THEN ASM_MESON_TAC[SOURCE_GAP_ABSTRACT;SOURCE_DEPTH_GAP]);;
let SOURCE_STRUCTURAL_POS_READING_NO_HOLES = prove
 (`!fuel r env ctx prog dep kb e st q lo hi. source_callsShift env r /\ source_callsFrames env r /\
   source_frame dep e /\ hi<=dep /\ (!i. lo<=i /\ i<hi ==> source_depthGap i e) /\
   source_nestPos r env ctx fuel prog dep kb e st=INR q ==>
   source_noHoles(source_closedHoles dep lo hi)(source_readAt dep(FST(SND q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_GAPS_READING_NO_HOLES THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_POS_FRAME;SOURCE_STRUCTURAL_WHNF_FRAMES];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_NEST_POS_GAP THEN
    MAP_EVERY EXISTS_TAC[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
      `dep:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`] THEN ASM_MESON_TAC[LTE_TRANS]]);;
let source_positivity_gaps_theorems=[
 "SOURCE_NEST_POS_GAP",SOURCE_NEST_POS_GAP;
 "SOURCE_STRUCTURAL_POS_READING_NO_HOLES",SOURCE_STRUCTURAL_POS_READING_NO_HOLES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE POSITIVITY GAPS VERIFIED] %s\n%!" name)source_positivity_gaps_theorems;;
