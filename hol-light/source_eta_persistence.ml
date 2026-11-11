(* Static structure reconstruction is retained when newly installed constants
   cannot supply either of the two structure heads in the invariant. *)
open Con_leche;;
open Source_reduce_retained;;
open Source_projection_types;;
open Source_eta_values;;
let SOURCE_ETA_VALUES_OTHER = prove
 (`!S cval env ci w. source_etaValues S cval env /\
   (!tn former caps c ctor np nf.
    Env_find(MK_env(CONS ci(env_consts env))(env_tables env))tn=SOME(CIIndAll former caps) /\
    Env_find(MK_env(CONS ci(env_consts env))(env_tables env))c=SOME(CICtor ctor np nf) /\
    caps_eta caps /\ caps_etaCtor caps=c /\ ~(MEM tn source_reservedBasisNames) /\ ~(MEM c source_reservedBasisNames) /\
    cv_lparams ctor=cv_lparams former ==> ~(ci_name ci=tn) /\ ~(ci_name ci=c)) ==>
   source_etaValues S(extend_cval(ci_name ci)w cval)(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_ETA_VALUES] THEN
  MAP_EVERY X_GEN_TAC[`tn:kname`;`former:constant_val`;`caps:ind_caps`;`c:kname`;`ctor:constant_val`;`np:num`;`nf:num`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(ci_name ci=tn) /\ ~(ci_name ci=c)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find env tn=SOME(CIIndAll former caps) /\ Env_find env c=SOME(CICtor ctor np nf)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `Env_find(MK_env(CONS ci(env_consts env))(env_tables env))tn=SOME(CIIndAll former caps)`;
      UNDISCH_TAC `Env_find(MK_env(CONS ci(env_consts env))(env_tables env))c=SOME(CICtor ctor np nf)`] THEN
    ASM_REWRITE_TAC[ENV_FIND;env_consts;find_const];ALL_TAC] THEN
  REPEAT GEN_TAC THEN ASM_SIMP_TAC[SOURCE_PROJECTION_HEAD;SOURCE_CONSTANT_OTHER_EXTENSION] THEN
  UNDISCH_TAC `source_etaValues S cval env` THEN REWRITE_TAC[SOURCE_ETA_VALUES;SOURCE_PROJECTION_HEAD] THEN
  DISCH_THEN(MP_TAC o SPECL[`tn:kname`;`former:constant_val`;`caps:ind_caps`;`c:kname`;`ctor:constant_val`;`np:num`;`nf:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_ACCEPT_TAC);;
let SOURCE_ETA_VALUES_NONSTRUCT = prove
 (`!S cval env ci w. source_etaValues S cval env /\
   (!cv caps. ~(ci=CIIndAll cv caps)) /\ (!cv np nf. ~(ci=CICtor cv np nf)) ==>
   source_etaValues S(extend_cval(ci_name ci)w cval)(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ETA_VALUES_OTHER THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ENV_FIND;env_consts;find_const] THEN
  ASM_CASES_TAC `ci_name ci=tn` THEN ASM_CASES_TAC `ci_name ci=c` THEN
  ASM_REWRITE_TAC[injectivity "option"] THEN ASM_MESON_TAC[]);;
let SOURCE_ETA_VALUES_RESERVED = prove
 (`!S cval env ci w. source_etaValues S cval env /\ MEM(ci_name ci)source_reservedBasisNames ==>
   source_etaValues S(extend_cval(ci_name ci)w cval)(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ETA_VALUES_OTHER THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;
let SOURCE_ETA_VALUES_ORDINARY = prove
 (`!S cval env cv value hint w. source_etaValues S cval env ==>
   source_etaValues S(extend_cval(cv_name cv)w cval)(MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env)) /\
   source_etaValues S(extend_cval(cv_name cv)w cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env)) /\
   source_etaValues S(extend_cval(cv_name cv)w cval)(MK_env(CONS(CIThm cv)(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIAxiom cv`;`w:(kname->num)->V`]SOURCE_ETA_VALUES_NONSTRUCT);
    MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIDefn cv value hint`;`w:(kname->num)->V`]SOURCE_ETA_VALUES_NONSTRUCT);
    MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIThm cv`;`w:(kname->num)->V`]SOURCE_ETA_VALUES_NONSTRUCT)] THEN
  ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"]);;
let source_eta_persistence_theorems = [
 "SOURCE_ETA_VALUES_OTHER",SOURCE_ETA_VALUES_OTHER;
 "SOURCE_ETA_VALUES_NONSTRUCT",SOURCE_ETA_VALUES_NONSTRUCT;
 "SOURCE_ETA_VALUES_RESERVED",SOURCE_ETA_VALUES_RESERVED;
 "SOURCE_ETA_VALUES_ORDINARY",SOURCE_ETA_VALUES_ORDINARY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ETA PERSISTENCE VERIFIED] %s\n%!" name)source_eta_persistence_theorems;;
