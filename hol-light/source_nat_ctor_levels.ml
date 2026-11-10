(* Nat constructor rules retain the source's untested universe arguments.
   Existing grading, rather than an extra runtime check, forces them empty. *)
open Con_leche;;
open Source_nat_reduction;;
open Nat_iota;;
let SOURCE_GRADED_CONST_NO_LEVELS = prove
 (`!S cval env phi rho c ci us. Env_find env c=SOME ci /\ cv_lparams(toConstantVal ci)=[] /\
   GradedDenoted S cval env(EConst c us)phi rho ==> us=[]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GradedDenoted] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `found:constant_info` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `found:constant_info=ci` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[injectivity "option"];ASM_MESON_TAC[LENGTH;LENGTH_EQ_NIL]]);;
let SOURCE_NAT_ZERO_ANY_RED = prove
 (`!S cval env phi d u us m z s. SetTheory S /\ NatInterpretation S env cval ==>
    source_redClaim S cval env phi d
      (mkAppN (EConst natRecName [u]) [m;z;s;EConst natZeroName us])
      (mkAppN (source_instantiateLevels [uParamName] [u] nat_zeroRhs) [m;z;s])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_RED_CLAIM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d m /\ source_frame d z /\ source_frame d s` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN; ALL]; ALL_TAC] THEN
  STRIP_ASSUME_TAC(SPEC `u:klevel` SOURCE_NAT_RHS_INSTANTIATED) THEN
  SUBST_ALL_TAC(ASSUME `source_instantiateLevels [uParamName] [u] nat_zeroRhs = instL [uParamName] [u] nat_zeroRhs`) THEN
  SUBST_ALL_TAC(ASSUME `source_instantiateLevels [uParamName] [u] nat_succRhs = instL [uParamName] [u] nat_succRhs`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_FRAME_MKAPPN; ALL] THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[SOURCE_LEAVES_SUB; mkAppN; SOURCE_FVARLEAVES; SOURCE_ZERO_RANGE_LEAVES; APPEND; MEM_APPEND; MEM] THEN MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `us:klevel list=[]` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC SOURCE_GRADED_CONST_NO_LEVELS THEN
    MAP_EVERY EXISTS_TAC [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`natZeroName`;`n_zeroRaw`] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[NatInterpretation];ALL_TAC] THEN
    REWRITE_TAC[n_zeroRaw;toConstantVal;cv_lparams] THEN
    UNDISCH_TAC `GradedDenoted S cval env(source_readAt d(mkAppN(EConst natRecName[u])[m;z;s;EConst natZeroName us]))phi rho` THEN
    REWRITE_TAC[SOURCE_READ_MKAPPN;MAP;SOURCE_READ_AT;SOURCE_CLOSEN;mkAppN;GradedDenoted] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `Gamma:kexpr list`; `u:klevel`;
    `source_readAt d m`; `source_readAt d z`; `source_readAt d s`] NAT_ZERO_GRED_SOUND) THEN
  ASM_REWRITE_TAC[GRedSem] THEN DISCH_THEN(MP_TAC o ISPECL [`phi:kname->num`; `rho:num->V`]) THEN
  UNDISCH_TAC `GradedDenoted S cval env (source_readAt d (mkAppN (EConst natRecName [u]) [m;z;s;EConst natZeroName []])) phi rho` THEN
  UNDISCH_TAC `~(interp S cval env (source_readAt d (mkAppN (EConst natRecName [u]) [m;z;s;EConst natZeroName []])) phi rho = st_pt S)` THEN
  ASM_SIMP_TAC[SOURCE_READ_MKAPPN; MAP; SOURCE_READ_AT; SOURCE_CLOSEN; SOURCE_CLOSE_NO_FVARS] THEN MESON_TAC[]);;
let SOURCE_NAT_SUCC_ANY_RED = prove
 (`!S cval env phi d u us m z s n. SetTheory S /\ NatInterpretation S env cval ==>
    source_redClaim S cval env phi d
      (mkAppN (EConst natRecName [u]) [m;z;s;EApp (EConst natSuccName us) n])
      (mkAppN (source_instantiateLevels [uParamName] [u] nat_succRhs) [m;z;s;n])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_RED_CLAIM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d m /\ source_frame d z /\ source_frame d s /\ source_frame d n` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN; SOURCE_FRAME_APP; ALL]; ALL_TAC] THEN
  STRIP_ASSUME_TAC(SPEC `u:klevel` SOURCE_NAT_RHS_INSTANTIATED) THEN
  SUBST_ALL_TAC(ASSUME `source_instantiateLevels [uParamName] [u] nat_zeroRhs = instL [uParamName] [u] nat_zeroRhs`) THEN
  SUBST_ALL_TAC(ASSUME `source_instantiateLevels [uParamName] [u] nat_succRhs = instL [uParamName] [u] nat_succRhs`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_FRAME_MKAPPN; ALL] THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[SOURCE_LEAVES_SUB; mkAppN; SOURCE_FVARLEAVES; SOURCE_ZERO_RANGE_LEAVES; APPEND; MEM_APPEND; MEM] THEN MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `us:klevel list=[]` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC SOURCE_GRADED_CONST_NO_LEVELS THEN
    MAP_EVERY EXISTS_TAC [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`natSuccName`;`n_succRaw`] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[NatInterpretation];ALL_TAC] THEN
    REWRITE_TAC[n_succRaw;toConstantVal;cv_lparams] THEN
    UNDISCH_TAC `GradedDenoted S cval env(source_readAt d(mkAppN(EConst natRecName[u])[m;z;s;EApp(EConst natSuccName us)n]))phi rho` THEN
    REWRITE_TAC[SOURCE_READ_MKAPPN;MAP;SOURCE_READ_AT;SOURCE_CLOSEN;mkAppN;GradedDenoted] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `Gamma:kexpr list`; `u:klevel`;
    `source_readAt d m`; `source_readAt d z`; `source_readAt d s`; `source_readAt d n`] NAT_SUCC_GRED_SOUND) THEN
  ASM_REWRITE_TAC[GRedSem] THEN DISCH_THEN(MP_TAC o ISPECL [`phi:kname->num`; `rho:num->V`]) THEN
  UNDISCH_TAC `GradedDenoted S cval env (source_readAt d (mkAppN (EConst natRecName [u]) [m;z;s;EApp (EConst natSuccName []) n])) phi rho` THEN
  UNDISCH_TAC `~(interp S cval env (source_readAt d (mkAppN (EConst natRecName [u]) [m;z;s;EApp (EConst natSuccName []) n])) phi rho = st_pt S)` THEN
  ASM_SIMP_TAC[SOURCE_READ_MKAPPN; MAP; SOURCE_READ_AT; SOURCE_CLOSEN; SOURCE_CLOSE_NO_FVARS] THEN MESON_TAC[]);;
let source_nat_ctor_levels_theorems = [
 "SOURCE_GRADED_CONST_NO_LEVELS",SOURCE_GRADED_CONST_NO_LEVELS;
 "SOURCE_NAT_ZERO_ANY_RED",SOURCE_NAT_ZERO_ANY_RED;
 "SOURCE_NAT_SUCC_ANY_RED",SOURCE_NAT_SUCC_ANY_RED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NAT CTOR LEVELS VERIFIED] %s\n%!" name)source_nat_ctor_levels_theorems;;
