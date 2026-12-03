(* Exact full firing guard transport. Stored pin and type frames are
   derived from concrete syntactic scope invariants and the actual lookups. *)
open Con_leche;;
open Source_iota;;
open Source_rule_scope;;
open Source_shift_iota_lists;;
let SOURCE_STORED_NESTED_PINS_CLOSED = prove
 (`!env c cv mI rP rules rl ls pins. source_rulesScoped env /\
   Env_find env c=SOME(CIRec cv mI rP rules) /\ MEM rl rules /\ rr_fire rl=FireNested ls pins ==>
   ALL(\pin. source_fvarRange pin=0)pins`,
  REWRITE_TAC[SOURCE_RULES_SCOPED;SOURCE_PINS_SCOPED;GSYM ALL_MEM] THEN MESON_TAC[]);;
let SOURCE_STORED_TYPE_SHIFT = prove
 (`!env c ci p us. source_envScoped env /\ Env_find env c=SOME ci ==>
   source_depthShift p(source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))=
   source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_DEPTH_SHIFT_SELF THEN
  REWRITE_TAC[SOURCE_LEVELS_RANGE] THEN ASM_MESON_TAC[SOURCE_SCOPE_DECLARATION;SOURCE_CLOSED_WITH_PARAMS;LE_0]);;
let SOURCE_DEPTH_FIRE_CHECK = prove
 (`!env r mode c cv mI rP rules cj cvj np nf rl us usj xs ms p d.
   source_callsShift env r /\ source_callsFrames env r /\ source_envScoped env /\ source_rulesScoped env /\
   Env_find env c=SOME(CIRec cv mI rP rules) /\ Env_find env cj=SOME(CICtor cvj np nf) /\ MEM rl rules /\
   LENGTH xs=mI+1 /\ p<=d /\ ALL(source_frame d)xs /\ ALL(source_frame d)ms ==>
   source_fireCheck mode r env(SUC d)cv mI rP rl cvj us usj(MAP(source_depthShift p)xs)(MAP(source_depthShift p)ms)=
   source_fireCheck mode r env d cv mI rP rl cvj us usj xs ms`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!ls pins. rr_fire rl=FireNested ls pins ==> ALL(\pin. source_fvarRange pin=0)pins` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_STORED_NESTED_PINS_CLOSED];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_frame d)(SND(source_recFireComparands rl(cv_lparams cv)us(cv_lparams cvj)xs rP))`
   ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_STORED_COMPARANDS_FRAME];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d(source_instantiateLevels(cv_lparams cvj)usj(cv_type cvj)) /\
   source_depthShift p(source_instantiateLevels(cv_lparams cvj)usj(cv_type cvj))=
   source_instantiateLevels(cv_lparams cvj)usj(cv_type cvj)` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`env:kenv`;`cj:kname`;`CICtor cvj np nf`;`d:num`;`usj:klevel list`]SOURCE_STORED_TYPE_FRAME) THEN
    MP_TAC(SPECL[`env:kenv`;`cj:kname`;`CICtor cvj np nf`;`p:num`;`usj:klevel list`]SOURCE_STORED_TYPE_SHIFT) THEN
    ASM_REWRITE_TAC[toConstantVal] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`ms:kexpr list`;`env:kenv`;`r:source_calls`;`p:num`;`d:num`;
   `source_instantiateLevels(cv_lparams cvj)usj(cv_type cvj)`]SOURCE_DEPTH_IOTA_CERTIFICATES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ALL(source_frame d)(rule_drop rP(rule_take mI xs))` ASSUME_TAC THENL
   [ASM_MESON_TAC[RULE_ALL_TAKE_DROP];ALL_TAC] THEN
  MP_TAC(ISPECL[`env:kenv`;`r:source_calls`;`p:num`;`d:num`;`mI:num`;`rP:num`;`rr_ctorParams rl`;
   `source_instantiateLevels(cv_lparams cvj)usj(cv_type cvj)`;`ms:kexpr list`;`rule_drop rP(rule_take mI(xs:kexpr list))`]
   SOURCE_DEPTH_IOTA_INDICES) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`rl:rec_rule`;`cv_lparams cv`;`us:klevel list`;`cv_lparams cvj`;`xs:kexpr list`;`rP:num`;`p:num`]
   SOURCE_DEPTH_FIRE_COMPARANDS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_FIRE_CHECK;LET_DEF;LET_END_DEF] THEN
  ASM_SIMP_TAC[SOURCE_DEPTH_FIRE_COMPARANDS;FST;SND;GSYM RULE_MAP_TAKE;GSYM RULE_MAP_DROP;
   SOURCE_DEPTH_DEFEQ_LIST;RULE_ALL_TAKE_DROP]);;
let source_shift_fire_check_theorems=[
 "SOURCE_STORED_NESTED_PINS_CLOSED",SOURCE_STORED_NESTED_PINS_CLOSED;
 "SOURCE_STORED_TYPE_SHIFT",SOURCE_STORED_TYPE_SHIFT;
 "SOURCE_DEPTH_FIRE_CHECK",SOURCE_DEPTH_FIRE_CHECK];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT FIRE CHECK VERIFIED] %s\n%!" name)source_shift_fire_check_theorems;;
