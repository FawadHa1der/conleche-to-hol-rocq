(* Source-framed soundness of actual Eq.rec firing. The exact operational
   decomposition proves the output independent of the prepared major. *)
open Con_leche;;
open Source_syntax;;
open Source_frame;;
open Source_parameters;;
open Source_constants;;
open Source_context;;
open Source_claims;;
open Source_iota;;
open Source_nat_reduction;;
open Source_eq_execution;;
open Eq_iota_reduction;;
let SOURCE_EQ_RHS_CLOSED = prove
 (`source_closedWithParams[u1ParamName;uParamName]source_eqRhs`,
  REWRITE_TAC[SOURCE_CLOSED_WITH_PARAMS;SOURCE_EQ_RHS;SOURCE_EQ_RULE;e_recRaw;HD;rr_rhs;
    e_recMotive;e_recMinor;e_ap3;e_ap2;e_eqConst;e_reflConst;e_u;e_u1;
    SOURCE_EXPR_PARAMS;SOURCE_LEVEL_PARAMS;SOURCE_FVARRANGE;SOURCE_BVARBOUND;ALL;MEM] THEN
  CONV_TAC NUM_REDUCE_CONV);;
let SOURCE_EQ_RHS_INSTANTIATED = prove
 (`!u v. source_fvarRange(source_instantiateLevels[u1ParamName;uParamName][v;u]source_eqRhs)=0 /\
   source_bvarBound(source_instantiateLevels[u1ParamName;uParamName][v;u]source_eqRhs)=0 /\
   source_instantiateLevels[u1ParamName;uParamName][v;u]source_eqRhs=instL[u1ParamName;uParamName][v;u]source_eqRhs`,
  REPEAT GEN_TAC THEN STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_CLOSED_WITH_PARAMS]SOURCE_EQ_RHS_CLOSED) THEN
  ASM_SIMP_TAC[SOURCE_INSTANTIATE_LEVELS_LEGACY;LENGTH;SOURCE_INSTL_RANGE;SOURCE_INSTL_BOUND]);;
let SOURCE_EQ_RED = prove
 (`!S cval env phi d u v A x m r y h. SetTheory S /\ EnvModel_pred S env cval /\ EqInterpretation S env cval ==>
   source_redClaim S cval env phi d(mkAppN(EConst eqRecName[v;u])[A;x;m;r;y;h])
     (mkAppN(source_instantiateLevels[u1ParamName;uParamName][v;u]source_eqRhs)[A;x;m;r])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_RED_CLAIM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d A /\ source_frame d x /\ source_frame d m /\ source_frame d r` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;ALL];ALL_TAC] THEN
  STRIP_ASSUME_TAC(SPECL[`u:klevel`;`v:klevel`]SOURCE_EQ_RHS_INSTANTIATED) THEN
  SUBST_ALL_TAC(ASSUME `source_instantiateLevels[u1ParamName;uParamName][v;u]source_eqRhs=instL[u1ParamName;uParamName][v;u]source_eqRhs`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_FRAME_MKAPPN;ALL] THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[SOURCE_LEAVES_SUB;mkAppN;SOURCE_FVARLEAVES;SOURCE_ZERO_RANGE_LEAVES;APPEND;MEM_APPEND;MEM] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`rho:num->V`;
    `u:klevel`;`v:klevel`;`source_readAt d A`;`source_readAt d x`;`source_readAt d m`;
    `source_readAt d r`;`source_readAt d y`;`source_readAt d h`]EQ_REDUCT_GRADED_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `GradedDenoted S cval env(source_readAt d(mkAppN(EConst eqRecName[v;u])[A;x;m;r;y;h]))phi rho` THEN
  UNDISCH_TAC `~(interp S cval env(source_readAt d(mkAppN(EConst eqRecName[v;u])[A;x;m;r;y;h]))phi rho=st_pt S)` THEN
  ASM_SIMP_TAC[SOURCE_READ_MKAPPN;MAP;SOURCE_READ_AT;SOURCE_CLOSEN;SOURCE_CLOSE_NO_FVARS] THEN MESON_TAC[]);;
let SOURCE_EQ_RUN_SOUND = prove
 (`!S cval env phi d mode calls u v A x m r y h out.
   SetTheory S /\ EnvModel_pred S env cval /\ EqInterpretation S env cval /\
   source_runIota mode calls env d(mkAppN(EConst eqRecName[v;u])[A;x;m;r;y;h])=INR(SOME out) ==>
   source_redClaim S cval env phi d(mkAppN(EConst eqRecName[v;u])[A;x;m;r;y;h])out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`mode:source_mode`;`calls:source_calls`;`env:kenv`;`d:num`;`u:klevel`;`v:klevel`;
    `A:kexpr`;`x:kexpr`;`m:kexpr`;`r:kexpr`;`y:kexpr`;`h:kexpr`;`out:kexpr`]SOURCE_EQ_RUN_OUTPUT) THEN
  ASM_SIMP_TAC[EQ_INTERPRETATION] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[EQ_INTERPRETATION];DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SOURCE_EQ_RED THEN ASM_REWRITE_TAC[]]);;
let source_eq_reduction_theorems = [
 "SOURCE_EQ_RHS_CLOSED",SOURCE_EQ_RHS_CLOSED;
 "SOURCE_EQ_RHS_INSTANTIATED",SOURCE_EQ_RHS_INSTANTIATED;
 "SOURCE_EQ_RED",SOURCE_EQ_RED;
 "SOURCE_EQ_RUN_SOUND",SOURCE_EQ_RUN_SOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE EQ REDUCTION VERIFIED] %s\n%!" name)source_eq_reduction_theorems;;
