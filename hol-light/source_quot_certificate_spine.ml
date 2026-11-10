(* Full constructor certificates reconstruct the graded Quot.mk spine and
   determine its value in Prop; no additional checker test is introduced. *)
open Con_leche;;
open Set_model_quot;;
open Set_theory_quotient;;
open Source_certified_spine;;
open Source_quot_certificates;;
open Quot_spine_values;;
open Quot_lift_reduction;;
let SOURCE_QUOT_MK_CERTIFICATE_GRADED = prove
 (`!S cval r env phi d Gamma rho u A R a. SetTheory S /\ GradedEnvModel S env cval /\
   Env_find env quotMkName=SOME q_mkRaw /\
   (!e ty. source_call_infer r env d e=INR ty ==> source_fullClaim S cval env phi d e ty) /\
   (!x y. source_call_defeq r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
   GSat S cval env Gamma phi rho /\ ALL(source_iotaGood S cval env phi d Gamma rho)[A;R;a] /\
   source_iotaCertsFull[A;R;a]r env d(source_quotMkTy u)=INR T ==>
   GradedDenoted S cval env(source_readAt d(mkAppN(EConst quotMkName[u])[A;R;a]))phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(Gamma:kexpr list)=d` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL;SOURCE_IOTA_GOOD;SOURCE_CTXOKS];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_CERTIFIED_SPINE_GRADED THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`Gamma:kexpr list`;`source_quotMkTy u`] THEN
  ASM_SIMP_TAC[SOURCE_QUOT_MK_TYPE_GOOD;SOURCE_QUOT_MK_TYPE_GRADED;LENGTH;
    GSYM ONE;GSYM(num_CONV `2`);GSYM(num_CONV `3`);SOURCE_QUOT_MK_TYPE_ARITY] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;GradedDenoted] THEN EXISTS_TAC `q_mkRaw` THEN
    ASM_REWRITE_TAC[q_mkRaw;toConstantVal;cv_lparams;LENGTH];ALL_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`quotMkName`;`q_mkRaw`;
    `phi:kname->num`;`rho:num->V`;`[u:klevel]`]GEM_TYPE) THEN
  ASM_REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;SOURCE_QUOT_MK_TYPE_READ;
    q_mkRaw;toConstantVal;cv_lparams;cv_type;LENGTH] THEN MESON_TAC[]);;
let SOURCE_QUOT_MK_CERTIFICATE_POINT = prove
 (`!S cval r env phi d Gamma rho u A R a. SetTheory S /\ GradedEnvModel S env cval /\
   QuotInterpretation S env cval /\
   (!e ty. source_call_infer r env d e=INR ty ==> source_fullClaim S cval env phi d e ty) /\
   (!x y. source_call_defeq r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
   GSat S cval env Gamma phi rho /\ ALL(source_iotaGood S cval env phi d Gamma rho)[A;R;a] /\
   source_iotaCertsFull[A;R;a]r env d(source_quotMkTy u)=INR T /\ Level_eval phi u=0 ==>
   interp S cval env(source_readAt d(mkAppN(EConst quotMkName[u])[A;R;a]))phi rho=st_pt S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Env_find env quotMkName=SOME q_mkRaw` ASSUME_TAC THENL
   [ASM_MESON_TAC[QUOT_INTERPRETATION];ALL_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`r:source_calls`;`env:kenv`;`phi:kname->num`;
    `d:num`;`Gamma:kexpr list`;`rho:num->V`;`u:klevel`;`A:kexpr`;`R:kexpr`;`a:kexpr`]SOURCE_QUOT_MK_CERTIFICATE_DOMAINS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN] THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN
  ASM_SIMP_TAC[SPINE_INTERP_APPS;MAP;QUOT_MK_HEAD_INTERP] THEN
  MP_TAC(ISPECL[`S:st_ops`;`Level_eval phi u`;`interp S cval env(source_readAt d A)phi rho`;
    `interp S cval env(source_readAt d R)phi rho`;`interp S cval env(source_readAt d a)phi rho`]QUOT_MK_SPINE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[c_quotClass;st_pt]);;
let source_quot_certificate_spine_theorems = [
 "SOURCE_QUOT_MK_CERTIFICATE_GRADED",SOURCE_QUOT_MK_CERTIFICATE_GRADED;
 "SOURCE_QUOT_MK_CERTIFICATE_POINT",SOURCE_QUOT_MK_CERTIFICATE_POINT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE QUOT CERTIFICATE SPINE VERIFIED] %s\n%!" name)source_quot_certificate_spine_theorems;;
