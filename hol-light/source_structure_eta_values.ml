(* Checked argument comparisons feed the stored value reconstruction law. *)
open Con_leche;;
open Spine_model;;
open Plain_rule;;
open Io_grade;;
open Source_syntax;;
open Source_context;;
open Source_claims;;
open Source_nat_reduction;;
open Source_projection_types;;
open Source_comparison_values;;
open Source_eta_values;;
let SOURCE_STRUCTURE_ETA_AT = prove
 (`!S cval env phi d Gamma rho a b wtb c us ctor np nf tn vs former caps.
   source_etaValues S cval env /\ source_compareReady S cval env phi d Gamma rho a /\
   source_compareReady S cval env phi d Gamma rho b /\ source_compareReady S cval env phi d Gamma rho wtb /\
   GSat S cval env Gamma phi rho /\ getAppFn a=EConst c us /\ Env_find env c=SOME(CICtor ctor np nf) /\
   getAppFn wtb=EConst tn vs /\ Env_find env tn=SOME(CIIndAll former caps) /\
   caps_eta caps /\ caps_etaCtor caps=c /\ ~(MEM tn source_reservedBasisNames) /\ ~(MEM c source_reservedBasisNames) /\
   cv_lparams ctor=cv_lparams former /\ LENGTH vs=LENGTH(cv_lparams former) /\ uc_equivList us vs=SOME T /\
   LENGTH(getAppArgs a)=np+nf /\ LENGTH(getAppArgs wtb)=caps_etaParams caps /\
   source_towerSlotsAll env tn(caps_etaFields caps) /\
   GIOMem S cval env phi(source_readAt d wtb)rho(interp S cval env(source_readAt d b)phi rho) /\
   ~(interp S cval env(source_readAt d a)phi rho=st_pt S) /\ ~(interp S cval env(source_readAt d b)phi rho=st_pt S) /\
   ALL2(source_defeqClaim S cval env phi d)(rule_take(caps_etaParams caps)(getAppArgs a))(getAppArgs wtb) /\
   ALL2(source_defeqClaim S cval env phi d)(rule_drop(caps_etaParams caps)(getAppArgs a))
    (MAP(\i. EProj tn i b)(source_indices(caps_etaFields caps))) ==>
   interp S cval env(source_readAt d a)phi rho=interp S cval env(source_readAt d b)phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_compareReady S cval env phi d Gamma rho)(getAppArgs a) /\
   ALL(source_compareReady S cval env phi d Gamma rho)(getAppArgs wtb)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_COMPARE_ARGS];ALL_TAC] THEN
  SUBGOAL_THEN `ALL2(source_weakEq S)
   (rule_take(caps_etaParams caps)(MAP(\e. interp S cval env(source_readAt d e)phi rho)(getAppArgs a)))
   (MAP(\e. interp S cval env(source_readAt d e)phi rho)(getAppArgs wtb))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RULE_MAP_TAKE] THEN MATCH_MP_TAC SOURCE_COMPARE_VALUES THEN
    EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_COMPARE_TAKE_DROP];ALL_TAC] THEN
  SUBGOAL_THEN `ALL2(source_weakEq S)
   (rule_drop(caps_etaParams caps)(MAP(\e. interp S cval env(source_readAt d e)phi rho)(getAppArgs a)))
   (MAP(\i. st_field S(SUC i)(interp S cval env(source_readAt d b)phi rho))(source_indices(caps_etaFields caps)))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RULE_MAP_DROP;GSYM(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
     `d:num`;`rho:num->V`;`tn:kname`;`b:kexpr`;`caps_etaFields caps`]SOURCE_PROJECTION_VALUES)] THEN MATCH_MP_TAC SOURCE_COMPARE_VALUES THEN
    EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_COMPARE_TAKE_DROP;SOURCE_COMPARE_PROJECTIONS];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt d a=mkAppN(EConst c us)(MAP(source_readAt d)(getAppArgs a))` ASSUME_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN ASM_REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt d wtb=mkAppN(EConst tn vs)(MAP(source_readAt d)(getAppArgs wtb))` ASSUME_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN ASM_REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN];ALL_TAC] THEN
  MP_TAC(ISPECL[`MAP(source_readAt d)(getAppArgs a)`;`S:st_ops`;`cval:kname->(kname->num)->V`;
   `env:kenv`;`phi:kname->num`;`rho:num->V`;`EConst c us`]GRADED_SPINE_INV) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_COMPARE_READY];ALL_TAC] THEN
  REWRITE_TAC[GSYM MAP_o;o_DEF;SOURCE_PROJECTION_HEAD_RHO] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(us:klevel list)=LENGTH(cv_lparams ctor)` ASSUME_TAC THENL
   [UNDISCH_TAC `GradedDenoted S cval env(EConst c us)phi rho` THEN
    REWRITE_TAC[GradedDenoted] THEN DISCH_THEN(X_CHOOSE_THEN `ci:constant_info`STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ci=CICtor ctor np nf` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[injectivity "option"];ASM_REWRITE_TAC[toConstantVal]];ALL_TAC] THEN
  MP_TAC(ISPECL[`MAP(source_readAt d)(getAppArgs wtb)`;`S:st_ops`;`cval:kname->(kname->num)->V`;
   `env:kenv`;`phi:kname->num`;`rho:num->V`;`EConst tn vs`]GRADED_SPINE_INV) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_COMPARE_READY];ALL_TAC] THEN
  REWRITE_TAC[GSYM MAP_o;o_DEF;SOURCE_PROJECTION_HEAD_RHO] THEN STRIP_TAC THEN
  UNDISCH_TAC `GIOMem S cval env phi(source_readAt d wtb)rho(interp S cval env(source_readAt d b)phi rho)` THEN
  ASM_REWRITE_TAC[GIOMem;SPINE_INTERP_APPS;GSYM MAP_o;o_DEF;SOURCE_PROJECTION_HEAD_RHO] THEN STRIP_TAC THEN
  UNDISCH_TAC `~(interp S cval env(source_readAt d a)phi rho=st_pt S)` THEN
  ASM_REWRITE_TAC[SPINE_INTERP_APPS;GSYM MAP_o;o_DEF;SOURCE_PROJECTION_HEAD_RHO] THEN DISCH_TAC THEN
  UNDISCH_TAC `source_etaValues S cval env` THEN REWRITE_TAC[SOURCE_ETA_VALUES] THEN
  DISCH_THEN(MP_TAC o SPECL[`tn:kname`;`former:constant_val`;`caps:ind_caps`;`c:kname`;`ctor:constant_val`;`np:num`;`nf:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL[`phi:kname->num`;`us:klevel list`;`vs:klevel list`;
   `MAP(\e. interp S cval env(source_readAt d e)phi rho)(getAppArgs a)`;
   `MAP(\e. interp S cval env(source_readAt d e)phi rho)(getAppArgs wtb)`;
   `interp S cval env(source_readAt d b)phi rho`]) THEN
  ASM_REWRITE_TAC[LENGTH_MAP;SPINE_INTERP_APPS;GSYM MAP_o;o_DEF;SOURCE_PROJECTION_HEAD_RHO]);;
let source_structure_eta_values_theorems = ["SOURCE_STRUCTURE_ETA_AT",SOURCE_STRUCTURE_ETA_AT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE STRUCTURE ETA VALUES VERIFIED] %s\n%!" name)source_structure_eta_values_theorems;;
