(* Syntactic scope required by stored recursor execution. These predicates
   state concrete stored fields and are separate from semantic rule laws. *)
open Con_leche;;
open Source_iota;;
open Source_value_scope;;
open Source_projection_run;;
open Source_shift_calls;;
let SOURCE_PINS_SCOPED = new_definition
 `source_pinsScoped rP pins <=> ALL(\pin. source_fvarRange pin=0 /\ source_bvarBound pin<=rP)pins`;;
let SOURCE_RULES_SCOPED = new_definition
 `source_rulesScoped env <=> !c cv mI rP rules. Env_find env c=SOME(CIRec cv mI rP rules) ==>
   rP<=mI+1 /\ (!rl ls pins. MEM rl rules /\ rr_fire rl=FireNested ls pins ==> source_pinsScoped rP pins)`;;
let SOURCE_RULE_RHS_SCOPED = new_definition
 `source_ruleRhsScoped env <=> !c cv mI rP rules. Env_find env c=SOME(CIRec cv mI rP rules) ==>
   ALL(\rl. source_fvarRange(rr_rhs rl)=0 /\ source_bvarBound(rr_rhs rl)=0)rules`;;
let SOURCE_CLOSED_LEVELS_FRAME = prove
 (`!e ks us d. source_fvarRange e=0 /\ source_bvarBound e=0 ==> source_frame d(source_instantiateLevels ks us e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN
  ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND]);;
let SOURCE_STORED_TYPE_FRAME = prove
 (`!env c ci d us. source_envScoped env /\ Env_find env c=SOME ci ==>
   source_frame d(source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CLOSED_LEVELS_FRAME THEN
  ASM_MESON_TAC[SOURCE_SCOPE_DECLARATION;SOURCE_CLOSED_WITH_PARAMS]);;
let SOURCE_INST_SPINE_FRAME = prove
 (`!xs d e. ALL(source_frame d)xs /\ source_wscoped d e /\ source_leavesBounded e /\ source_bvarBound e<=LENGTH xs ==>
   source_frame d(source_instSpine xs(LENGTH xs-1)e)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_INST_SPINE;LENGTH;LE;SOURCE_FRAME] THEN MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ALL;LENGTH;SUC_SUB1;SOURCE_INST_SPINE] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_FRAME]) THEN
  ASM_MESON_TAC[SOURCE_INSTANTIATE_WSCOPED;SOURCE_INSTANTIATE_BOUNDED_LEAVES;SOURCE_BOUND_INSTANTIATE]);;
let SOURCE_RULE_TAKE_LENGTH = prove
 (`!n xs:A list. n<=LENGTH xs ==> LENGTH(rule_take n xs)=n`,
  INDUCT_TAC THEN REWRITE_TAC[rule_take;LENGTH] THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `xs:A list`(cases "list")) THEN
  ASM_SIMP_TAC[rule_take;LENGTH;LE_SUC;LE;NOT_SUC]);;
let SOURCE_RULE_NESTED_PIN_FRAME = prove
 (`!xs d rP pin lps us. ALL(source_frame d)xs /\ rP<=LENGTH xs /\
   source_fvarRange pin=0 /\ source_bvarBound pin<=rP ==>
   source_frame d(source_instSpine(rule_take rP xs)(rP-1)(source_instantiateLevels lps us pin))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(rule_take rP (xs:kexpr list))=rP` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_RULE_TAKE_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `rP-1=LENGTH(rule_take rP (xs:kexpr list))-1` SUBST1_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_INST_SPINE_FRAME THEN
  ASM_SIMP_TAC[RULE_ALL_TAKE_DROP;SOURCE_LEVELS_BOUND] THEN
  SUBGOAL_THEN `source_fvarRange(source_instantiateLevels lps us pin)=0` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_ZERO_RANGE_SCOPED;SOURCE_LEAVES_BOUNDED;SOURCE_ZERO_RANGE_LEAVES;MEM]);;
let SOURCE_STORED_COMPARANDS_FRAME = prove
 (`!env c cv mI rP rules rl d us ctorLps xs.
   source_rulesScoped env /\ Env_find env c=SOME(CIRec cv mI rP rules) /\ MEM rl rules /\
   LENGTH xs=mI+1 /\ ALL(source_frame d)xs ==>
   ALL(source_frame d)(SND(source_recFireComparands rl(cv_lparams cv)us ctorLps xs rP))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rP<=mI+1 /\ (!ls pins. rr_fire rl=FireNested ls pins ==> source_pinsScoped rP pins)`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_RULES_SCOPED];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_REC_FIRE_COMPARANDS] THEN
  STRUCT_CASES_THEN SUBST_ALL_TAC(ISPEC `rr_fire rl`(cases "rec_fire")) THEN
  REWRITE_TAC[SND] THENL [ASM_MESON_TAC[RULE_ALL_TAKE_DROP];ALL_TAC] THEN
  REWRITE_TAC[ALL_MAP;GSYM ALL_MEM;o_DEF] THEN X_GEN_TAC `pin:kexpr` THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_RULE_NESTED_PIN_FRAME THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_PINS_SCOPED;ALL_MEM]);;
let source_rule_scope_theorems=[
 "SOURCE_CLOSED_LEVELS_FRAME",SOURCE_CLOSED_LEVELS_FRAME;
 "SOURCE_STORED_TYPE_FRAME",SOURCE_STORED_TYPE_FRAME;
 "SOURCE_INST_SPINE_FRAME",SOURCE_INST_SPINE_FRAME;
 "SOURCE_RULE_TAKE_LENGTH",SOURCE_RULE_TAKE_LENGTH;
 "SOURCE_RULE_NESTED_PIN_FRAME",SOURCE_RULE_NESTED_PIN_FRAME;
 "SOURCE_STORED_COMPARANDS_FRAME",SOURCE_STORED_COMPARANDS_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RULE SCOPE VERIFIED] %s\n%!" name)source_rule_scope_theorems;;
