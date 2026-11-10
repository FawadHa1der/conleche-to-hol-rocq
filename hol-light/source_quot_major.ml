(* Quot.lift's actual graded spine supplies the domain of its original
   major. Full certificates handle preparation at the proof point. *)
open Con_leche;;
open Source_argument_certified;;
open Source_quot_prepared_value;;
open Source_certified_spine;;
open Quot_spine_values;;
open Quot_lift_reduction;;
let SOURCE_QUOT_LIFT_MAJOR_DOMAIN = prove
 (`!S cval env phi rho d u v A R D f h major. SetTheory S /\ QuotInterpretation S env cval /\
   GradedDenoted S cval env(source_readAt d(mkAppN(EConst quotLiftName[u;v])[A;R;D;f;h;major]))phi rho /\
   ~(interp S cval env(source_readAt d(mkAppN(EConst quotLiftName[u;v])[A;R;D;f;h;major]))phi rho=st_pt S) ==>
   st_mem S(interp S cval env(source_readAt d major)phi rho)
    (c_quotSet(st_core S)(Level_eval phi u)(interp S cval env(source_readAt d A)phi rho)(interp S cval env(source_readAt d R)phi rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`MAP(source_readAt d)[A:kexpr;R;D;f;h;major]`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`phi:kname->num`;`rho:num->V`;`EConst quotLiftName[u;v]`]GRADED_SPINE_INV) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `GradedDenoted S cval env(source_readAt d(mkAppN(EConst quotLiftName[u;v])[A;R;D;f;h;major]))phi rho` THEN
    REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_QUOT_READ_CONSTANT];ALL_TAC] THEN
  ASM_SIMP_TAC[MAP;ALL;QUOT_LIFT_HEAD_INTERP] THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`S:st_ops`;`Level_eval phi u`;`Level_eval phi v`;
    `interp S cval env(source_readAt d A)phi rho`;`interp S cval env(source_readAt d R)phi rho`;
    `interp S cval env(source_readAt d D)phi rho`;`interp S cval env(source_readAt d f)phi rho`;
    `interp S cval env(source_readAt d h)phi rho`;`interp S cval env(source_readAt d major)phi rho`]QUOT_LIFT_SPINE_DOMAINS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `~(interp S cval env(source_readAt d(mkAppN(EConst quotLiftName[u;v])[A;R;D;f;h;major]))phi rho=st_pt S)` THEN
    ASM_SIMP_TAC[SOURCE_READ_MKAPPN;SOURCE_QUOT_READ_CONSTANT;SPINE_INTERP_APPS;MAP;QUOT_LIFT_HEAD_INTERP];MESON_TAC[]]);;
let SOURCE_QUOT_LIFT_MAJOR_RED = prove
 (`!S cval r env phi d mode u v us A R D f h major A' R' a.
   SetTheory S /\ GradedEnvModel S env cval /\ QuotInterpretation S env cval /\ source_verifiedChecks mode /\
   (!e ty. source_call_infer r env d e=INR ty ==> source_fullClaim S cval env phi d e ty) /\
   (!x y. source_call_defeq r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
   source_redClaim S cval env phi d major(mkAppN(EConst quotMkName us)[A';R';a]) /\
   source_fireCheck mode r env d(toConstantVal q_liftRaw)5 5 source_quotLiftRule(toConstantVal q_mkRaw)
     [u;v]us[A;R;D;f;h;major][A';R';a]=INR T ==>
   source_redClaim S cval env phi d(mkAppN(EConst quotLiftName[u;v])[A;R;D;f;h;major])
    (mkAppN(EConst quotLiftName[u;v])[A;R;D;f;h;mkAppN(EConst quotMkName us)[A';R';a]])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[mkAppN] THEN
  MATCH_MP_TAC SOURCE_RED_ARGUMENT_CERTIFIED THEN CONJ_TAC THENL
   [ASM_MESON_TAC[mkAppN];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_iotaGood S cval env phi d Gamma rho major` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_FRAME_APP;SOURCE_CTX_APP;SOURCE_LEAVES_GR_APP]) THEN
    ASM_REWRITE_TAC[SOURCE_IOTA_GOOD];ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[mkAppN]SOURCE_QUOT_PREPARED_VALUE) THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`Gamma:kexpr list`;`mode:source_mode`;`u:klevel`;`v:klevel`;
    `A:kexpr`;`R:kexpr`;`D:kexpr`;`f:kexpr`;`h:kexpr`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_IOTA_GOOD_RED;mkAppN];
    UNDISCH_TAC `GradedDenoted S cval env(source_readAt d(EApp(EApp(EApp(EApp(EApp(EApp(EConst quotLiftName[u;v])A)R)D)f)h)major))phi rho` THEN
    REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;GradedDenoted] THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN MESON_TAC[];
    MATCH_MP_TAC(REWRITE_RULE[mkAppN]SOURCE_QUOT_LIFT_MAJOR_DOMAIN) THEN
    MAP_EVERY EXISTS_TAC[`v:klevel`;`D:kexpr`;`f:kexpr`;`h:kexpr`] THEN ASM_REWRITE_TAC[mkAppN];
    ASM_MESON_TAC[mkAppN]]);;
let source_quot_major_theorems = [
 "SOURCE_QUOT_LIFT_MAJOR_DOMAIN",SOURCE_QUOT_LIFT_MAJOR_DOMAIN;
 "SOURCE_QUOT_LIFT_MAJOR_RED",SOURCE_QUOT_LIFT_MAJOR_RED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE QUOT MAJOR VERIFIED] %s\n%!" name)source_quot_major_theorems;;
