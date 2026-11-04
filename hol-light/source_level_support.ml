(* Stored syntax depends only on its declared universe parameters. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
open Source_parameters;;
open Source_constants;;
open Graded_kernel;;
open Source_context;;
let SOURCE_SUBST_ID_GO = prove
 (`!ks n. Level_subst_go ks (MAP LParam ks) n=if MEM n ks then LParam n else LZero`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; LEVEL_SUBST_GO; LEVEL_SUBST_HEAD; MEM] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;
let SOURCE_LEVEL_IDENTITY = prove
 (`!u ks. source_levelParams ks u ==> Level_subst ks (MAP LParam ks) u=u`,
  MATCH_MP_TAC level_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_LEVEL_PARAMS; LEVEL_SUBST; SOURCE_SUBST_ID_GO] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;
let SOURCE_LEVELS_IDENTITY = prove
 (`!us ks. ALL (source_levelParams ks) us ==> MAP (Level_subst ks (MAP LParam ks)) us=us`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; ALL] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_LEVEL_IDENTITY]);;
let SOURCE_EXPR_IDENTITY = prove
 (`!e ks. source_exprParams ks e ==> instL ks (MAP LParam ks) e=e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_EXPR_PARAMS; instL] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_LEVEL_IDENTITY; SOURCE_LEVELS_IDENTITY]);;
let SOURCE_RESTRICT_CONGR = prove
 (`!ks phi psi. (!n. MEM n ks ==> phi n=psi n) ==>
    Level_substFn phi ks (MAP LParam ks)=Level_substFn psi ks (MAP LParam ks)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM; LEVEL_SUBSTFN; SOURCE_SUBST_ID_GO] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[LEVEL_EVAL]);;
let SOURCE_INTERP_PARAM_SUPPORT = prove
 (`!e ks S cval env phi psi rho. source_exprParams ks e /\ (!n. MEM n ks ==> phi n=psi n) ==>
    interp S cval env e phi rho=interp S cval env e psi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Level_substFn phi ks (MAP LParam ks)=Level_substFn psi ks (MAP LParam ks)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RESTRICT_CONGR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`e:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`ks:kname list`;`MAP LParam ks`;`rho:num->V`] INTERP_INSTL) THEN
  MP_TAC(ISPECL [`e:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`psi:kname->num`;`ks:kname list`;`MAP LParam ks`;`rho:num->V`] INTERP_INSTL) THEN
  ASM_SIMP_TAC[SOURCE_EXPR_IDENTITY]);;
let SOURCE_SUBSTITUTIONS_AGREE = prove
 (`!ks us phi. LENGTH ks=LENGTH us ==> !n. MEM n ks ==>
    Level_eval phi (uc_subst_go ks us n)=Level_substFn phi ks us n`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_SUBST_GO_LEGACY; LEVEL_SUBSTFN]);;
let SOURCE_RAW_TYPE_GRADED = prove
 (`!S cval env c ci phi rho. GradedEnvModel S env cval /\ Env_find env c=SOME ci /\
    source_closedWithParams (cv_lparams(toConstantVal ci)) (cv_type(toConstantVal ci)) ==>
    source_gradedTy S cval env phi rho (cv_type(toConstantVal ci))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`c:kname`;`ci:constant_info`;`phi:kname->num`;`rho:num->V`;
    `MAP LParam (cv_lparams(toConstantVal ci))`] GEM_TYPE) THEN
  ASM_SIMP_TAC[LENGTH_MAP; SOURCE_EXPR_IDENTITY; REWRITE_RULE[SOURCE_CLOSED_WITH_PARAMS] (ASSUME `source_closedWithParams (cv_lparams(toConstantVal ci)) (cv_type(toConstantVal ci))`)] THEN
  REWRITE_TAC[SOURCE_GRADEDTY] THEN MESON_TAC[]);;
let source_level_support_theorems = [
 "SOURCE_SUBST_ID_GO",SOURCE_SUBST_ID_GO;
 "SOURCE_LEVEL_IDENTITY",SOURCE_LEVEL_IDENTITY;
 "SOURCE_LEVELS_IDENTITY",SOURCE_LEVELS_IDENTITY;
 "SOURCE_EXPR_IDENTITY",SOURCE_EXPR_IDENTITY;
 "SOURCE_RESTRICT_CONGR",SOURCE_RESTRICT_CONGR;
 "SOURCE_INTERP_PARAM_SUPPORT",SOURCE_INTERP_PARAM_SUPPORT;
 "SOURCE_SUBSTITUTIONS_AGREE",SOURCE_SUBSTITUTIONS_AGREE;
 "SOURCE_RAW_TYPE_GRADED",SOURCE_RAW_TYPE_GRADED];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE LEVEL SUPPORT VERIFIED] %s\n%!" name) source_level_support_theorems;;
