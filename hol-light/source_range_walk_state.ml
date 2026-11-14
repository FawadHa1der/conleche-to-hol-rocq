(* Closure of every retained constructor normal form through the actual
   fueled positivity walk, including recursive mutual-container expansion. *)
open Con_leche;;
open Source_range_container_run;;
open Source_normal_walk_cases;;
let SOURCE_NEST_POS_RANGE_STATE = prove
 (`!fuel r env stored ctx prog dep kb e st q.
   source_whnfFrames r env /\ source_envScoped stored /\ source_ctxFind ctx=Env_find stored /\
   ALL(\a. source_fvarRange a<=source_ctxNumParams ctx)(source_ctxParams ctx) /\ source_nestStackRange ctx prog /\
   source_frame dep e /\ source_nfsRange(source_ctxNumParams ctx) st /\
   source_nestPos r env ctx fuel prog dep kb e st=INR q ==> source_nfsRange(source_ctxNumParams ctx)(SND(SND q))`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_NEST_POS;SOURCE_FAIL;distinctness "sum"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `dep:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`]SOURCE_NEST_POS_STATE_CASES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `w:kexpr` STRIP_ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[];
    SUBGOAL_THEN `source_frame dep(EForall A B)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_WHNF_FRAMES];ALL_TAC] THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_FRAME_PI_PARTS](ASSUME `source_frame dep(EForall A B)`)) THEN
    SUBGOAL_THEN `source_frame(SUC dep)(source_inst1(EFVar dep A)0 B)` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`stored:kenv`;`ctx:source_nest_ctx`;
      `prog:source_nest_hole list`;`SUC dep`;`SUC kb`;`source_inst1(EFVar dep A)0 B`;`st:source_nest_state`;
      `qr:source_nest_kind#(kexpr#source_nest_state)`]) THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `ALL(source_frame dep)(getAppArgs w)` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_FRAME_APP_ARGS THEN ASM_MESON_TAC[SOURCE_WHNF_FRAMES];ALL_TAC] THEN
    SUBGOAL_THEN `source_nfsRange(source_ctxNumParams ctx)(SND(res:source_nest_kind#source_nest_state))` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_NEST_CONT_RANGE_STATE THEN
      MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`stored:kenv`;`fuel:num`;
       `prog:source_nest_hole list`;`dep:num`;`kb:num`;`n:kname`;`us:klevel list`;`getAppArgs w`;`st:source_nest_state`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`stored:kenv`;`ctx:source_nest_ctx`;
       `prog':source_nest_hole list`;`d:num`;`0`;`e':kexpr`;`before:source_nest_state`;
       `q':source_nest_kind#(kexpr#source_nest_state)`]) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[]]]);;
let source_range_walk_state_theorems=[
 "SOURCE_NEST_POS_RANGE_STATE",SOURCE_NEST_POS_RANGE_STATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RANGE WALK STATE VERIFIED] %s\n%!" name)source_range_walk_state_theorems;;
