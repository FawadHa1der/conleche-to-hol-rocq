(* Constructed quotient readings and the source-framed propositional recursor.
   Quot.ind is proof-valued; Quot.lift additionally needs its domain contract. *)
open Con_leche;;
open Set_model_quot;;
open Source_syntax;;
open Source_parameters;;
open Source_constants;;
open Source_claims;;
open Source_iota;;
open Source_iota_facts;;
open Source_nat_reduction;;
open Source_major;;
open Source_quot_execution;;
open Spine_model;;
let QUOT_INTERPRETATION = new_definition
 `QuotInterpretation S env cval <=>
    Env_find env quotName = SOME q_raw /\ Env_find env quotMkName = SOME q_mkRaw /\
    Env_find env quotLiftName = SOME q_liftRaw /\ Env_find env quotIndName = SOME q_indRaw /\
    Env_find env quotSoundName = SOME q_soundRaw /\
    (!psi. cval quotName psi = c_quotV (st_core S) (psi uParamName)) /\
    (!psi. cval quotMkName psi = c_quotMkV (st_core S) (psi uParamName)) /\
    (!psi. cval quotLiftName psi = c_quotLiftV (st_core S) (psi uParamName) (psi vParamName)) /\
    (!psi. cval quotIndName psi = st_pt S) /\ (!psi. cval quotSoundName psi = st_pt S)`;;
let QUOT_INSTALLED_VALUES = prove
 (`!S cval psi. q_soundVal S cval quotName psi = c_quotV (st_core S) (psi uParamName) /\
    q_soundVal S cval quotMkName psi = c_quotMkV (st_core S) (psi uParamName) /\
    q_soundVal S cval quotLiftName psi = c_quotLiftV (st_core S) (psi uParamName) (psi vParamName) /\
    q_soundVal S cval quotIndName psi = st_pt S /\ q_soundVal S cval quotSoundName psi = st_pt S`,
  REWRITE_TAC[q_soundVal; q_indVal; q_liftVal; q_mkVal; q_formerVal; extend_cval; Q_NAMES; EQ_SYM_EQ;
    c_quotIndV; c_quotSoundV; st_pt]);;
let QUOT_INSTALLED_INTERPRETATION = prove
 (`!S env cval. QuotInterpretation S (q_installedEnv env) (q_soundVal S cval)`,
  REWRITE_TAC[QUOT_INTERPRETATION; SOURCE_QUOT_INSTALLED_LOOKUPS; QUOT_INSTALLED_VALUES]);;
let SOURCE_QUOT_RHS_CLOSED = prove
 (`source_closedWithParams [uParamName;vParamName] source_quotLiftRhs /\
   source_closedWithParams [uParamName] source_quotIndRhs`,
  REWRITE_TAC[SOURCE_CLOSED_WITH_PARAMS; SOURCE_QUOT_LIFT_RHS; SOURCE_QUOT_IND_RHS;
    SOURCE_QUOT_LIFT_RULE; SOURCE_QUOT_IND_RULE; q_liftRaw; q_indRaw; HD; rr_rhs;
    q_liftF; q_liftH; q_indMotive; q_indMinor; q_rel; q_ap2; q_ap3; q_u; q_v; q_eqConst; q_quotConst; q_mkConst;
    SOURCE_EXPR_PARAMS; SOURCE_LEVEL_PARAMS; SOURCE_FVARRANGE; SOURCE_BVARBOUND; ALL; MEM] THEN CONV_TAC NUM_REDUCE_CONV);;
let SOURCE_QUOT_IND_RHS_INSTANTIATED = prove
 (`!u. source_fvarRange (source_instantiateLevels [uParamName] [u] source_quotIndRhs) = 0 /\
    source_bvarBound (source_instantiateLevels [uParamName] [u] source_quotIndRhs) = 0`,
  GEN_TAC THEN MATCH_MP_TAC SOURCE_INSTANTIATE_CLOSED THEN REWRITE_TAC[LENGTH] THEN
  MATCH_ACCEPT_TAC(CONJUNCT2 SOURCE_QUOT_RHS_CLOSED));;
let SOURCE_QUOT_IND_HEAD_POINT = prove
 (`!S env cval phi rho u. QuotInterpretation S env cval ==>
    interp S cval env (EConst quotIndName [u]) phi rho = st_pt S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[QUOT_INTERPRETATION] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`;
    `quotIndName`; `[u:klevel]`; `q_indRaw`] INTERP_ECONST_SOME) THEN ASM_REWRITE_TAC[]);;
let SOURCE_QUOT_IND_SPINE_POINT = prove
 (`!S env cval phi rho d u args. QuotInterpretation S env cval ==>
    interp S cval env (source_readAt d (mkAppN (EConst quotIndName [u]) args)) phi rho = st_pt S`,
  SIMP_TAC[SOURCE_READ_MKAPPN; SOURCE_READ_AT; SOURCE_CLOSEN; SPINE_INTERP_APPS; SOURCE_QUOT_IND_HEAD_POINT; SPINE_APPS_PT]);;
let SOURCE_QUOT_IND_RED = prove
 (`!S cval env phi d u u' A R motive f A' R' a. QuotInterpretation S env cval ==>
    source_redClaim S cval env phi d
      (mkAppN (EConst quotIndName [u]) [A;R;motive;f;mkAppN (EConst quotMkName [u']) [A';R';a]])
      (mkAppN (source_instantiateLevels [uParamName] [u] source_quotIndRhs) [A;R;motive;f;a])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_RED_CLAIM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d A /\ source_frame d R /\ source_frame d motive /\ source_frame d f /\ source_frame d a` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN; ALL]; ALL_TAC] THEN
  STRIP_ASSUME_TAC(SPEC `u:klevel` SOURCE_QUOT_IND_RHS_INSTANTIATED) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_FRAME_MKAPPN; ALL] THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[SOURCE_LEAVES_SUB; mkAppN; SOURCE_FVARLEAVES; SOURCE_ZERO_RANGE_LEAVES; APPEND; MEM_APPEND; MEM] THEN MESON_TAC[];
    ASM_SIMP_TAC[SOURCE_QUOT_IND_SPINE_POINT]]);;
let SOURCE_QUOT_IND_RUN_SOUND = prove
 (`!S cval env phi d u u' A R motive f A' R' a r out.
    source_runIota SourceVerified r (q_installedEnv env) d
      (mkAppN (EConst quotIndName [u]) [A;R;motive;f;mkAppN (EConst quotMkName [u']) [A';R';a]]) = INR (SOME out) ==>
    source_redClaim S (q_soundVal S cval) (q_installedEnv env) phi d
      (mkAppN (EConst quotIndName [u]) [A;R;motive;f;mkAppN (EConst quotMkName [u']) [A';R';a]]) out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_QUOT_IND_RUN_DECOMPOSE; SOURCE_OPTION_BOOL_BIND_SUCCESS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_QUOT_IND_RED THEN REWRITE_TAC[QUOT_INSTALLED_INTERPRETATION]);;
let source_quot_reduction_theorems = [
 "QUOT_INSTALLED_VALUES",QUOT_INSTALLED_VALUES;
 "QUOT_INSTALLED_INTERPRETATION",QUOT_INSTALLED_INTERPRETATION;
 "SOURCE_QUOT_RHS_CLOSED",SOURCE_QUOT_RHS_CLOSED;
 "SOURCE_QUOT_IND_RHS_INSTANTIATED",SOURCE_QUOT_IND_RHS_INSTANTIATED;
 "SOURCE_QUOT_IND_HEAD_POINT",SOURCE_QUOT_IND_HEAD_POINT;
 "SOURCE_QUOT_IND_SPINE_POINT",SOURCE_QUOT_IND_SPINE_POINT;
 "SOURCE_QUOT_IND_RED",SOURCE_QUOT_IND_RED;
 "SOURCE_QUOT_IND_RUN_SOUND",SOURCE_QUOT_IND_RUN_SOUND];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE QUOT REDUCTION VERIFIED] %s\n%!" name) source_quot_reduction_theorems;;
