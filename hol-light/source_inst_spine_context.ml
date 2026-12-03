(* Runtime prefix substitution preserves the annotated source context.
   Closed nested-rule pins acquire leaves only from actual call arguments. *)
open Con_leche;;
open Source_rule_scope;;
open Source_iota_fit;;
let SOURCE_INST_SPINE_CONTEXT = prove
 (`!xs S cval env phi d Gamma rho e k.
   source_ctxOkS S cval env phi d Gamma e /\ source_leavesGr S cval env phi d e rho /\
   ALL(\a. source_ctxOkS S cval env phi d Gamma a /\ source_leavesGr S cval env phi d a rho)xs ==>
   source_ctxOkS S cval env phi d Gamma(source_instSpine xs k e) /\
   source_leavesGr S cval env phi d(source_instSpine xs k e)rho`,
  LIST_INDUCT_TAC THENL
   [SIMP_TAC[SOURCE_INST_SPINE;ALL];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_INST_SPINE;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_CTX_INSTANTIATE;SOURCE_LEAVES_GR_INSTANTIATE]);;
let SOURCE_RULE_NESTED_PIN_GOOD = prove
 (`!S cval env phi d Gamma rho args rp pin ks us.
   LENGTH Gamma=d /\ ALL(source_iotaGood S cval env phi d Gamma rho)args /\
   rp<=LENGTH args /\ source_fvarRange pin=0 /\ source_bvarBound pin<=rp ==>
   source_iotaGood S cval env phi d Gamma rho
    (source_instSpine(rule_take rp args)(rp-1)(source_instantiateLevels ks us pin))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_IOTA_GOOD] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_RULE_NESTED_PIN_FRAME THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[ALL_MEM;SOURCE_IOTA_GOOD];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarLeaves(source_instantiateLevels ks us pin)=[]` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ZERO_RANGE_LEAVES THEN ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_INST_SPINE_CONTEXT THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
      `Gamma:kexpr list`;`source_instantiateLevels ks us pin`]SOURCE_CTX_NIL_LEAVES) THEN
    ASM_REWRITE_TAC[SOURCE_ZERO_RANGE_LEAVES;SOURCE_LEVELS_RANGE;SOURCE_CTXOK] THEN MESON_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_LEAVESGR;SOURCE_ZERO_RANGE_LEAVES;SOURCE_LEVELS_RANGE;MEM];
    MP_TAC(ISPECL[`rp:num`;`source_iotaGood S cval env phi d Gamma rho`;`args:kexpr list`]RULE_ALL_TAKE_DROP) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM ALL_MEM;SOURCE_IOTA_GOOD] THEN BETA_TAC THEN MESON_TAC[]]);;
let SOURCE_STORED_COMPARANDS_GOOD = prove
 (`!S cval env phi d Gamma rho c cv mI rp rules rl us ctorLps args.
   source_rulesScoped env /\ Env_find env c=SOME(CIRec cv mI rp rules) /\ MEM rl rules /\
   LENGTH args=mI+1 /\ LENGTH Gamma=d /\ ALL(source_iotaGood S cval env phi d Gamma rho)args ==>
   ALL(source_iotaGood S cval env phi d Gamma rho)
    (SND(source_recFireComparands rl(cv_lparams cv)us ctorLps args rp))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rp<=mI+1 /\ (!ls pins. rr_fire rl=FireNested ls pins ==> source_pinsScoped rp pins)`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_RULES_SCOPED];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_REC_FIRE_COMPARANDS] THEN
  STRUCT_CASES_THEN SUBST_ALL_TAC(ISPEC `rr_fire rl`(cases "rec_fire")) THEN
  REWRITE_TAC[SND] THENL [ASM_MESON_TAC[RULE_ALL_TAKE_DROP];ALL_TAC] THEN
  REWRITE_TAC[ALL_MAP;GSYM ALL_MEM;o_DEF] THEN X_GEN_TAC `pin:kexpr` THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_RULE_NESTED_PIN_GOOD THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_PINS_SCOPED;ALL_MEM]);;
let source_inst_spine_context_theorems=[
 "SOURCE_INST_SPINE_CONTEXT",SOURCE_INST_SPINE_CONTEXT;
 "SOURCE_RULE_NESTED_PIN_GOOD",SOURCE_RULE_NESTED_PIN_GOOD;
 "SOURCE_STORED_COMPARANDS_GOOD",SOURCE_STORED_COMPARANDS_GOOD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INST SPINE CONTEXT VERIFIED] %s\n%!" name)source_inst_spine_context_theorems;;
