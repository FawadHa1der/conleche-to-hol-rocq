(* A checked closed identity pin yields an unconditional identity, including
   proof-point functions: both readings belong to the same IsTy Pi space. *)
open Con_leche;;
open Spine_model;;
open Graded_kernel;;
open Graded_context;;
open Source_syntax;;
open Source_parameters;;
open Source_constants;;
open Source_claims;;
open Source_defeq;;
open Source_iota_fit;;
open Source_declaration_semantics;;
let SOURCE_CLOSED_DEFEQ_EQUAL = prove
 (`!S cval env phi a b ps qs rho U.
   source_closedWithParams ps a /\ source_closedWithParams qs b /\ source_defeqClaim S cval env phi 0 a b /\
   GradedDenoted S cval env a phi rho /\ GradedDenoted S cval env b phi rho /\ st_IsTy S U /\
   st_mem S (interp S cval env a phi rho)U /\ st_mem S (interp S cval env b phi rho)U ==>
   interp S cval env a phi rho=interp S cval env b phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`ps:kname list`;`a:kexpr`]
    SOURCE_DECLARATION_CLOSED_GOOD) THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`qs:kname list`;`b:kexpr`]
    SOURCE_DECLARATION_CLOSED_GOOD) THEN
  ASM_REWRITE_TAC[SOURCE_IOTA_GOOD] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ST_ISTY_EQ_OF_NONPT THEN MAP_EVERY EXISTS_TAC [`S:st_ops`;`U:V`] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`0`;`a:kexpr`;`b:kexpr`;
    `[]:kexpr list`;`rho:num->V`] SOURCE_DEFEQ_AT) THEN ASM_REWRITE_TAC[GSat]);;
let SOURCE_ID_LAMBDA_CLOSED = prove
 (`!c. source_closedWithParams [] (ELam (EConst c [])(EBVar 0))`,
  REWRITE_TAC[SOURCE_CLOSED_WITH_PARAMS; SOURCE_EXPR_PARAMS; SOURCE_FVARRANGE; SOURCE_BVARBOUND; ALL; MAX; LE_REFL; PRE]);;
let SOURCE_ID_LAMBDA_GRADED = prove
 (`!S cval env phi rho c. GradedDenoted S cval env (EConst c [])phi rho /\ st_IsTy S (interp S cval env (EConst c [])phi rho) ==>
   GradedDenoted S cval env (ELam (EConst c [])(EBVar 0))phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_REWRITE_TAC I [GradedDenoted] THEN
  ASM_REWRITE_TAC[CONJUNCT1 GradedDenoted] THEN
  EXISTS_TAC `\x:V. interp S cval env (EConst c [])phi (rho:num->V)` THEN ASM_SIMP_TAC[CONJUNCT1 interp; vpush]);;
let SOURCE_ID_LAMBDA_MEMBER = prove
 (`!S cval env phi rho c. SetTheory S /\ st_IsTy S (interp S cval env (EConst c [])phi rho) ==>
   st_mem S (interp S cval env (ELam (EConst c [])(EBVar 0))phi rho)
    (interp S cval env (EForall (EConst c [])(EConst c []))phi rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[interp; vpush] THEN STRIP_TAC THEN
  MATCH_MP_TAC ST_LAMV_MEM THEN ASM_REWRITE_TAC[]);;
let SOURCE_CLOSED_IDENTITY = prove
 (`!S cval env phi rho c ps value a. SetTheory S /\ source_closedWithParams ps value /\
   GradedDenoted S cval env value phi rho /\ GradedDenoted S cval env (EConst c [])phi rho /\
   st_IsTy S (interp S cval env (EConst c [])phi rho) /\
   st_mem S (interp S cval env value phi rho)(interp S cval env (EForall (EConst c [])(EConst c []))phi rho) /\
   source_defeqClaim S cval env phi 0 value(ELam (EConst c [])(EBVar 0)) /\
   st_mem S a(interp S cval env (EConst c [])phi rho) ==> st_app S (interp S cval env value phi rho)a=a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `interp S cval env value phi rho=interp S cval env (ELam (EConst c [])(EBVar 0))phi rho` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_DEFEQ_EQUAL THEN MAP_EVERY EXISTS_TAC
      [`ps:kname list`;`[]:kname list`;`interp S cval env (EForall (EConst c [])(EConst c []))phi (rho:num->V)`] THEN
    ASM_SIMP_TAC[SOURCE_ID_LAMBDA_CLOSED; SOURCE_ID_LAMBDA_GRADED; SOURCE_ID_LAMBDA_MEMBER; interp; ST_ISTY_PIV];
    ASM_SIMP_TAC[el 5 (CONJUNCTS interp); CONJUNCT1 interp; vpush; ST_APP_LAMV_ALL]]);;
let source_identity_certificate_theorems = [
 "SOURCE_CLOSED_DEFEQ_EQUAL",SOURCE_CLOSED_DEFEQ_EQUAL;
 "SOURCE_ID_LAMBDA_CLOSED",SOURCE_ID_LAMBDA_CLOSED;
 "SOURCE_ID_LAMBDA_GRADED",SOURCE_ID_LAMBDA_GRADED;
 "SOURCE_ID_LAMBDA_MEMBER",SOURCE_ID_LAMBDA_MEMBER;
 "SOURCE_CLOSED_IDENTITY",SOURCE_CLOSED_IDENTITY];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE IDENTITY CERTIFICATE VERIFIED] %s\n%!" name) source_identity_certificate_theorems;;
