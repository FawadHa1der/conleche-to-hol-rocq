(* Actual full telescope checks grade the application spine, including
   constructors whose value is the proof point. *)
open Con_leche;;
open Spine_model;;
open Source_iota_fit;;
open Source_iota_certificates;;
open Source_quot_lift;;
let SOURCE_IOTA_GOOD_RED = prove
 (`!S cval env phi d Gamma rho a b. source_redClaim S cval env phi d a b /\
   source_iotaGood S cval env phi d Gamma rho a ==> source_iotaGood S cval env phi d Gamma rho b`,
  REWRITE_TAC[SOURCE_IOTA_GOOD;SOURCE_RED_CLAIM] THEN MESON_TAC[SOURCE_CTX_SUB;SOURCE_LEAVES_GR_SUB]);;
let SOURCE_IOTA_FIT_ARGUMENTS = prove
 (`!args S cval env phi d rho ty. source_iotaFit args S cval env phi d rho ty ==>
   ALL(\a. GradedDenoted S cval env(source_readAt d a)phi rho)args`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN ASM_REWRITE_TAC[SOURCE_IOTA_FIT;ALL] THEN ASM_MESON_TAC[]);;
let SOURCE_CERTIFIED_SPINE_GRADED = prove
 (`!S cval r env phi d Gamma rho ty args f. SetTheory S /\
   (!a ta. source_call_infer r env d a=INR ta ==> source_fullClaim S cval env phi d a ta) /\
   (!a b. source_call_defeq r env d a b=INR T ==> source_defeqClaim S cval env phi d a b) /\
   GSat S cval env Gamma phi rho /\ source_iotaGood S cval env phi d Gamma rho ty /\
   ALL(source_iotaGood S cval env phi d Gamma rho)args /\
   GradedDenoted S cval env(source_readAt d ty)phi rho /\ source_teleArity(LENGTH args)ty /\
   GradedDenoted S cval env(source_readAt d f)phi rho /\
   st_mem S(interp S cval env(source_readAt d f)phi rho)(interp S cval env(source_readAt d ty)phi rho) /\
   source_iotaCertsFull args r env d ty=INR T ==>
   GradedDenoted S cval env(source_readAt d(mkAppN f args))phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_iotaFit args S cval env phi d rho ty` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_IOTA_CERTIFIED_FIT THEN MAP_EVERY EXISTS_TAC[`r:source_calls`;`Gamma:kexpr list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?rest. teleFit S cval env phi rho(source_readAt d ty)
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)args)rest` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_IOTA_FIT_TELEFIT THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_IOTA_GOOD];
     REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[ALL_MEM;SOURCE_IOTA_GOOD]];ALL_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `rho:num->V`;`rho:num->V`;`source_readAt d ty`;`rest:V`;`source_readAt d f`;
    `MAP(source_readAt d)args`]GRADED_OF_FIT) THEN
  ASM_REWRITE_TAC[GSYM MAP_o;o_DEF;ALL_MAP;GSYM SOURCE_READ_MKAPPN] THEN
  ASM_MESON_TAC[SOURCE_IOTA_FIT_ARGUMENTS]);;
let source_certified_spine_theorems = [
 "SOURCE_IOTA_GOOD_RED",SOURCE_IOTA_GOOD_RED;
 "SOURCE_IOTA_FIT_ARGUMENTS",SOURCE_IOTA_FIT_ARGUMENTS;
 "SOURCE_CERTIFIED_SPINE_GRADED",SOURCE_CERTIFIED_SPINE_GRADED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CERTIFIED SPINE VERIFIED] %s\n%!" name)source_certified_spine_theorems;;
