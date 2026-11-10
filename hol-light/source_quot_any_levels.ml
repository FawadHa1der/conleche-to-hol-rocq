(* Constructor universe arity is derived from semantic grading, as in the
   source checker; the firing path is not strengthened with a new guard. *)
open Con_leche;;
open Source_quot_lift;;
let SOURCE_QUOT_MK_GRADED_LEVELS = prove
 (`!S cval env phi rho d us A R a. Env_find env quotMkName=SOME q_mkRaw /\
   GradedDenoted S cval env(source_readAt d(mkAppN(EConst quotMkName us)[A;R;a]))phi rho ==>
   ?u. us=[u]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`MAP(source_readAt d)[A:kexpr;R;a]`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`phi:kname->num`;`rho:num->V`;`EConst quotMkName us`]GRADED_SPINE_INV) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `GradedDenoted S cval env(source_readAt d(mkAppN(EConst quotMkName us)[A;R;a]))phi rho` THEN
    REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_QUOT_READ_CONSTANT];ALL_TAC] THEN
  REWRITE_TAC[GradedDenoted] THEN
  ASM_REWRITE_TAC[injectivity "option";UNWIND_THM1;q_mkRaw;toConstantVal;cv_lparams;LENGTH] THEN
  REWRITE_TAC[LENGTH_EQ_CONS;LENGTH_EQ_NIL] THEN MESON_TAC[]);;
let SOURCE_QUOT_LIFT_FIRE_RED_ANY = prove
 (`!S cval mode r env phi d u v us A R D f h A' R' a.
    SetTheory S /\ GradedEnvModel S env cval /\ QuotInterpretation S env cval /\ Env_find env eqName = SOME eqCI /\
    source_verifiedChecks mode /\
    (!e ty. source_call_infer r env d e = INR ty ==> source_fullClaim S cval env phi d e ty) /\
    (!x y. source_call_defeq r env d x y = INR T ==> source_defeqClaim S cval env phi d x y) /\
    source_fireCheck mode r env d (toConstantVal q_liftRaw) 5 5 source_quotLiftRule (toConstantVal q_mkRaw) [u;v] us
      [A;R;D;f;h;mkAppN (EConst quotMkName us) [A';R';a]] [A';R';a] = INR T ==>
    source_redClaim S cval env phi d
      (mkAppN (EConst quotLiftName [u;v]) [A;R;D;f;h;mkAppN (EConst quotMkName us) [A';R';a]])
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
  SUBGOAL_THEN `?u':klevel. us=[u']` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_QUOT_MK_GRADED_LEVELS THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
      `rho:num->V`;`d:num`;`A':kexpr`;`R':kexpr`;`a:kexpr`] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL[`MAP(source_readAt d)[A:kexpr;R;D;f;h;mkAppN(EConst quotMkName us)[A';R';a]]`;
      `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
      `EConst quotLiftName[u;v]`]GRADED_SPINE_INV) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `GradedDenoted S cval env(source_readAt d(mkAppN(EConst quotLiftName[u;v])
       [A;R;D;f;h;mkAppN(EConst quotMkName us)[A';R';a]]))phi rho` THEN
      REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_QUOT_READ_CONSTANT];
      REWRITE_TAC[MAP;ALL] THEN MESON_TAC[]];ALL_TAC] THEN
  UNDISCH_TAC `us:klevel list=[u']` THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`mode:source_mode`;`r:source_calls`;`env:kenv`;
    `phi:kname->num`;`d:num`;`u:klevel`;`v:klevel`;`u':klevel`;`A:kexpr`;`R:kexpr`;`D:kexpr`;`f:kexpr`;`h:kexpr`;
    `A':kexpr`;`R':kexpr`;`a:kexpr`]SOURCE_QUOT_LIFT_FIRE_RED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_RED_AT THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[]);;
let source_quot_any_levels_theorems = [
 "SOURCE_QUOT_MK_GRADED_LEVELS",SOURCE_QUOT_MK_GRADED_LEVELS;
 "SOURCE_QUOT_LIFT_FIRE_RED_ANY",SOURCE_QUOT_LIFT_FIRE_RED_ANY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE QUOT ANY LEVELS VERIFIED] %s\n%!" name)source_quot_any_levels_theorems;;
