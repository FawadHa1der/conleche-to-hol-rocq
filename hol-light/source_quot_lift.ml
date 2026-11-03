(* Source-framed Quot.lift reduction at every universe and in both verified
   modes. Actual firing supplies the recursive full-check certificates. *)
open Con_leche;;
open Spine_model;;
open Graded_kernel;;
open Source_syntax;;
open Source_frame;;
open Source_context;;
open Source_claims;;
open Source_io_app;;
open Source_parameters;;
open Source_constants;;
open Source_inference;;
open Source_iota;;
open Source_iota_fit;;
open Source_iota_facts;;
open Source_nat_reduction;;
open Source_major;;
open Source_quot_execution;;
open Source_quot_reduction;;
open Quot_rule_graded;;
open Quot_lift_reduction;;
open Source_quot_fire;;
let SOURCE_QUOT_LIFT_RHS_INSTANTIATED = prove
 (`!u v. source_fvarRange (source_instantiateLevels [uParamName;vParamName] [u;v] source_quotLiftRhs) = 0 /\
    source_bvarBound (source_instantiateLevels [uParamName;vParamName] [u;v] source_quotLiftRhs) = 0 /\
    source_instantiateLevels [uParamName;vParamName] [u;v] source_quotLiftRhs = instL [uParamName;vParamName] [u;v] source_quotLiftRhs`,
  REPEAT GEN_TAC THEN STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_CLOSED_WITH_PARAMS] (CONJUNCT1 SOURCE_QUOT_RHS_CLOSED)) THEN
  ASM_SIMP_TAC[SOURCE_INSTANTIATE_LEVELS_LEGACY; LENGTH; SOURCE_INSTL_RANGE; SOURCE_INSTL_BOUND]);;
let SOURCE_QUOT_GOOD_SPINE = prove
 (`!args S cval env phi d Gamma rho f. source_iotaGood S cval env phi d Gamma rho (mkAppN f args) <=>
    source_iotaGood S cval env phi d Gamma rho f /\ ALL (source_iotaGood S cval env phi d Gamma rho) args`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[mkAppN; ALL] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_IOTA_GOOD; SOURCE_FRAME_APP; SOURCE_CTX_APP; SOURCE_LEAVES_GR_APP] THEN MESON_TAC[]);;
let SOURCE_QUOT_READ_CONSTANT = prove
 (`!d c us. source_readAt d (EConst c us) = EConst c us`, REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN]);;
let SOURCE_QUOT_LIFT_OUTPUT_READ = prove
 (`!d u v args. source_readAt d (mkAppN (source_instantiateLevels [uParamName;vParamName] [u;v] source_quotLiftRhs) args) =
    mkAppN (instL [uParamName;vParamName] [u;v] source_quotLiftRhs) (MAP (source_readAt d) args)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_READ_MKAPPN] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[SOURCE_READ_AT] THEN SIMP_TAC[SOURCE_CLOSE_NO_FVARS; SOURCE_QUOT_LIFT_RHS_INSTANTIATED]);;
let SOURCE_QUOT_LIFT_LEGACY_READ = prove
 (`!d u v. source_readAt d (instL [uParamName;vParamName] [u;v] source_quotLiftRhs) =
    instL [uParamName;vParamName] [u;v] source_quotLiftRhs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_READ_AT] THEN
  SIMP_TAC[SOURCE_CLOSE_NO_FVARS; SOURCE_INSTL_RANGE;
    REWRITE_RULE[SOURCE_CLOSED_WITH_PARAMS] (CONJUNCT1 SOURCE_QUOT_RHS_CLOSED)]);;
let SOURCE_QUOT_LIFT_FIRE_RED = prove
 (`!S cval mode r env phi d u v u' A R D f h A' R' a.
    SetTheory S /\ GradedEnvModel S env cval /\ QuotInterpretation S env cval /\ Env_find env eqName = SOME eqCI /\
    source_verifiedChecks mode /\
    (!e ty. source_call_infer r env d e = INR ty ==> source_fullClaim S cval env phi d e ty) /\
    (!x y. source_call_defeq r env d x y = INR T ==> source_defeqClaim S cval env phi d x y) /\
    source_fireCheck mode r env d (toConstantVal q_liftRaw) 5 5 source_quotLiftRule (toConstantVal q_mkRaw) [u;v] [u']
      [A;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]] [A';R';a] = INR T ==>
    source_redClaim S cval env phi d
      (mkAppN (EConst quotLiftName [u;v]) [A;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]])
      (mkAppN (source_instantiateLevels [uParamName;vParamName] [u;v] source_quotLiftRhs) [A;R;D;f;h;a])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_RED_CLAIM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `Env_find env quotName = SOME q_raw /\ Env_find env quotMkName = SOME q_mkRaw /\ EnvModel_pred S env cval`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[QUOT_INTERPRETATION; GEM_LEGACY]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d A /\ source_frame d R /\ source_frame d D /\ source_frame d f /\ source_frame d h /\ source_frame d a`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN; ALL]; ALL_TAC] THEN
  STRIP_ASSUME_TAC(ISPECL [`u:klevel`; `v:klevel`] SOURCE_QUOT_LIFT_RHS_INSTANTIATED) THEN
  ASSUME_TAC(REWRITE_RULE[ASSUME `source_instantiateLevels [uParamName;vParamName] [u;v] source_quotLiftRhs = instL [uParamName;vParamName] [u;v] source_quotLiftRhs`]
    (ASSUME `source_fvarRange (source_instantiateLevels [uParamName;vParamName] [u;v] source_quotLiftRhs) = 0`)) THEN
  ASSUME_TAC(REWRITE_RULE[ASSUME `source_instantiateLevels [uParamName;vParamName] [u;v] source_quotLiftRhs = instL [uParamName;vParamName] [u;v] source_quotLiftRhs`]
    (ASSUME `source_bvarBound (source_instantiateLevels [uParamName;vParamName] [u;v] source_quotLiftRhs) = 0`)) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_FRAME_MKAPPN; ALL] THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[SOURCE_LEAVES_SUB; mkAppN; SOURCE_FVARLEAVES; SOURCE_ZERO_RANGE_LEAVES; APPEND; MEM_APPEND; MEM] THEN MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_iotaGood S cval env phi d Gamma rho
    (mkAppN (EConst quotLiftName [u;v]) [A;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]])` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_IOTA_GOOD]; ALL_TAC] THEN
  SUBGOAL_THEN `ALL (source_iotaGood S cval env phi d Gamma rho) [A';R';a]` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`[A:kexpr;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]]`; `S:st_ops`;
      `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `d:num`; `Gamma:kexpr list`; `rho:num->V`;
      `EConst quotLiftName [u;v]`] SOURCE_QUOT_GOOD_SPINE) THEN ASM_REWRITE_TAC[ALL] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`[A':kexpr;R';a]`; `S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`;
      `d:num`; `Gamma:kexpr list`; `rho:num->V`; `EConst quotMkName [u']`] SOURCE_QUOT_GOOD_SPINE) THEN
    ASM_REWRITE_TAC[ALL] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `mode:source_mode`; `r:source_calls`; `env:kenv`; `phi:kname->num`;
    `d:num`; `Gamma:kexpr list`; `rho:num->V`; `u:klevel`; `v:klevel`; `u':klevel`; `A:kexpr`; `R:kexpr`; `D:kexpr`;
    `f:kexpr`; `h:kexpr`; `A':kexpr`; `R':kexpr`; `a:kexpr`] SOURCE_QUOT_LIFT_FIRE_GUARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_QUOT_LIFT_OUTPUT_READ; MAP] THEN
  MP_TAC(ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `phi:kname->num`; `rho:num->V`;
    `u:klevel`; `v:klevel`; `u':klevel`; `source_readAt d A`; `source_readAt d R`; `source_readAt d D`;
    `source_readAt d f`; `source_readAt d h`; `source_readAt d A'`; `source_readAt d R'`; `source_readAt d a`]
    QUOT_LIFT_REDUCT_GRADED_VALUE) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `GradedDenoted S cval env (source_readAt d (mkAppN (EConst quotLiftName [u;v])
    [A;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]])) phi rho` THEN
  UNDISCH_TAC `~(interp S cval env (source_readAt d (mkAppN (EConst quotLiftName [u;v])
    [A;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]])) phi rho = st_pt S)` THEN
  ASM_SIMP_TAC[SOURCE_READ_MKAPPN; MAP; SOURCE_QUOT_READ_CONSTANT; SOURCE_QUOT_LIFT_LEGACY_READ] THEN MESON_TAC[]);;
let SOURCE_QUOT_LIFT_RUN_SOUND = prove
 (`!S cval mode r env phi d u v u' A R D f h A' R' a out.
    SetTheory S /\ GradedEnvModel S env cval /\ QuotInterpretation S env cval /\ Env_find env eqName = SOME eqCI /\
    source_verifiedChecks mode /\
    (!e ty. source_call_infer r env d e = INR ty ==> source_fullClaim S cval env phi d e ty) /\
    (!x y. source_call_defeq r env d x y = INR T ==> source_defeqClaim S cval env phi d x y) /\
    source_runIota mode r env d (mkAppN (EConst quotLiftName [u;v])
      [A;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]]) = INR (SOME out) ==>
    source_redClaim S cval env phi d
      (mkAppN (EConst quotLiftName [u;v]) [A;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]]) out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Env_find env quotMkName = SOME q_mkRaw /\ Env_find env quotLiftName = SOME q_liftRaw` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[QUOT_INTERPRETATION]; ALL_TAC] THEN
  UNDISCH_TAC `source_runIota mode r env d (mkAppN (EConst quotLiftName [u;v])
    [A;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]]) = INR (SOME out)` THEN
  ASM_SIMP_TAC[SOURCE_QUOT_LIFT_RUN_GENERAL; SOURCE_OPTION_BOOL_BIND_SUCCESS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_QUOT_LIFT_FIRE_RED THEN
  MAP_EVERY EXISTS_TAC [`mode:source_mode`; `r:source_calls`] THEN ASM_REWRITE_TAC[]);;
let source_quot_lift_theorems = [
 "SOURCE_QUOT_LIFT_RHS_INSTANTIATED",SOURCE_QUOT_LIFT_RHS_INSTANTIATED;
 "SOURCE_QUOT_GOOD_SPINE",SOURCE_QUOT_GOOD_SPINE;
 "SOURCE_QUOT_READ_CONSTANT",SOURCE_QUOT_READ_CONSTANT;
 "SOURCE_QUOT_LIFT_OUTPUT_READ",SOURCE_QUOT_LIFT_OUTPUT_READ;
 "SOURCE_QUOT_LIFT_LEGACY_READ",SOURCE_QUOT_LIFT_LEGACY_READ;
 "SOURCE_QUOT_LIFT_FIRE_RED",SOURCE_QUOT_LIFT_FIRE_RED;
 "SOURCE_QUOT_LIFT_RUN_SOUND",SOURCE_QUOT_LIFT_RUN_SOUND];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE QUOT LIFT VERIFIED] %s\n%!" name) source_quot_lift_theorems;;
