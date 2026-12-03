(* Actual selected-rule execution retains its stored RHS, prefix and
   constructor fields. Structural scope premises are explicit stored facts. *)
open Con_leche;;
open Source_iota;;
open Source_iota_facts;;
open Source_rule_scope;;
open Source_shift_fire_check;;
let SOURCE_STORED_RHS_FRAME = prove
 (`!env c cv mI rP rules rl us d. source_ruleRhsScoped env /\
   Env_find env c=SOME(CIRec cv mI rP rules) /\ MEM rl rules ==>
   source_frame d(source_instantiateLevels(cv_lparams cv)us(rr_rhs rl))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CLOSED_LEVELS_FRAME THEN
  ASM_MESON_TAC[SOURCE_RULE_RHS_SCOPED;ALL_MEM]);;
let SOURCE_STORED_RHS_SHIFT = prove
 (`!env c cv mI rP rules rl us p. source_ruleRhsScoped env /\
   Env_find env c=SOME(CIRec cv mI rP rules) /\ MEM rl rules ==>
   source_depthShift p(source_instantiateLevels(cv_lparams cv)us(rr_rhs rl))=
   source_instantiateLevels(cv_lparams cv)us(rr_rhs rl)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_DEPTH_SHIFT_SELF THEN REWRITE_TAC[SOURCE_LEVELS_RANGE] THEN
  ASM_MESON_TAC[SOURCE_RULE_RHS_SCOPED;ALL_MEM;LE_0]);;
let SOURCE_IOTA_PREPARED_FRAME = prove
 (`!env r mode c cv mI rP rules us xs major d v.
   source_ruleRhsScoped env /\ Env_find env c=SOME(CIRec cv mI rP rules) /\
   ALL(source_frame d)xs /\ source_frame d major /\
   source_iotaPrepared mode r env d cv mI rP rules us xs major=INR(SOME v) ==> source_frame d v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_IOTA_PREPARED_SUCCESS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_FRAME_MKAPPN;ALL_APPEND] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_STORED_RHS_FRAME;SOURCE_SELECTED_RULE_STORED];
    ASM_MESON_TAC[RULE_ALL_TAKE_DROP;SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP]]);;
let source_prepared_match_case_tac : tactic = fun (asl,w as g) ->
 let tm=find_term(fun tm -> let h,args=strip_comb tm in is_const h && fst(dest_const h)="_MATCH" && length args=2)w in
 let scrutinee=hd(snd(strip_comb tm)) in let h,args=strip_comb scrutinee in
 let scrutinee=if is_const h && fst(dest_const h)="SOME" then hd args else scrutinee in
 let ty=type_of scrutinee in let ctor,_=dest_type ty in
 let ct=if ctor="option" then cases "option" else if ty=`:constant_info` then cases "constant_info" else failwith "prepared match" in
 (if is_var scrutinee then STRUCT_CASES_THEN SUBST_ALL_TAC else STRUCT_CASES_THEN ASSUME_TAC)(ISPEC scrutinee ct)g;;
let SOURCE_DEPTH_IOTA_PREPARED = prove
 (`!env r mode c cv mI rP rules us xs major p d.
   source_callsShift env r /\ source_callsFrames env r /\ source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\
   Env_find env c=SOME(CIRec cv mI rP rules) /\ LENGTH xs=mI+1 /\ p<=d /\
   ALL(source_frame d)xs /\ source_frame d major ==>
   source_iotaPrepared mode r env(SUC d)cv mI rP rules us(MAP(source_depthShift p)xs)(source_depthShift p major)=
   source_depthMap(source_optionMap(source_depthShift p))(source_iotaPrepared mode r env d cv mI rP rules us xs major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_frame d)(getAppArgs major)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP];ALL_TAC] THEN
  SUBGOAL_THEN `!cj cvj np nf rl usj. Env_find env cj=SOME(CICtor cvj np nf) /\ source_findRecRule rules cj=SOME rl ==>
   source_fireCheck mode r env(SUC d)cv mI rP rl cvj us usj(MAP(source_depthShift p)xs)(MAP(source_depthShift p)(getAppArgs major))=
   source_fireCheck mode r env d cv mI rP rl cvj us usj xs(getAppArgs major)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_DEPTH_FIRE_CHECK;SOURCE_SELECTED_RULE_STORED];ALL_TAC] THEN
  SUBGOAL_THEN `!rl. MEM rl rules ==> source_depthShift p(source_instantiateLevels(cv_lparams cv)us(rr_rhs rl))=
   source_instantiateLevels(cv_lparams cv)us(rr_rhs rl)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_STORED_RHS_SHIFT];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_IOTA_PREPARED;SOURCE_DEPTH_SHIFT_HEAD;SOURCE_DEPTH_SHIFT_ARGS;LENGTH_MAP;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn major`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_DEPTH_MAP;SOURCE_OPTION_MAP] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_OPTION_MAP] THEN NO_TAC) THEN
  REPEAT(source_prepared_match_case_tac THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_OPTION_MAP]) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_OPTION_MAP] THEN
  SUBGOAL_THEN `!rl. source_findRecRule rules a0=SOME rl ==> MEM rl rules` ASSUME_TAC THENL
   [MESON_TAC[SOURCE_SELECTED_RULE_STORED];ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  (fun (asl,w as g) ->
   let left=hd(snd(strip_comb(lhs w))) in
   let original=List.nth(snd(strip_comb(rhs w)))1 in
   let right=hd(snd(strip_comb original)) in
   (SUBGOAL_THEN(mk_eq(left,right))SUBST1_TAC THENL [ASM_MESON_TAC[];ALL_TAC])g) THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_UNCHANGED THEN X_GEN_TAC `ok:bool` THEN DISCH_TAC THEN BETA_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_OPTION_MAP;SOURCE_DEPTH_SHIFT_APPS;
   GSYM RULE_MAP_TAKE;GSYM RULE_MAP_DROP;MAP_APPEND] THEN ASM_MESON_TAC[]);;
let source_shift_iota_prepared_theorems=[
 "SOURCE_STORED_RHS_FRAME",SOURCE_STORED_RHS_FRAME;
 "SOURCE_STORED_RHS_SHIFT",SOURCE_STORED_RHS_SHIFT;
 "SOURCE_IOTA_PREPARED_FRAME",SOURCE_IOTA_PREPARED_FRAME;
 "SOURCE_DEPTH_IOTA_PREPARED",SOURCE_DEPTH_IOTA_PREPARED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT IOTA PREPARED VERIFIED] %s\n%!" name)source_shift_iota_prepared_theorems;;
