(* The actual positivity normalizer preserves graded source readings.
   Each output is either unchanged, its actual weak-head result, or a Pi
   rebuilt from the recursively checked codomain. All cases use the same
   source reduction judgment as the operational checker. *)
open Con_leche;;
open Source_syntax;;
open Source_claims;;
open Source_semantic_services;;
open Source_nest_records;;
open Source_nest_walk;;
open Source_positivity_output;;
open Source_type_reduction;;
let SOURCE_NEST_POS_RED = prove
 (`!fuel S cval env phi r ctx prog dep kb e st q. SetTheory S /\ source_callsSound S cval env phi r /\
   source_nestPos r env ctx fuel prog dep kb e st=INR q ==>
   source_redClaim S cval env phi dep e(FST(SND q))`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_NEST_POS;SOURCE_FAIL;distinctness "sum"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `dep:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`]
    SOURCE_NEST_POS_OUTPUT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:kexpr` STRIP_ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[SOURCE_RED_REFL];ASM_MESON_TAC[SOURCE_CALLS_SOUND];ALL_TAC] THEN
  SUBGOAL_THEN `source_redClaim S cval env phi(SUC dep)(source_inst1(EFVar dep A)0 B)
    (FST(SND(qr:source_nest_kind#(kexpr#source_nest_state))))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
      `r:source_calls`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`SUC dep`;`SUC kb`;
      `source_inst1(EFVar dep A)0 B`;`st:source_nest_state`;`qr:source_nest_kind#(kexpr#source_nest_state)`]) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_RED_TRANS THEN EXISTS_TAC `EForall A B` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SOUND];MATCH_MP_TAC SOURCE_RED_FORALL_OPEN THEN ASM_REWRITE_TAC[]]);;
let SOURCE_NEST_POS_TYPE_READING = prove
 (`!S cval env phi r ctx fuel prog d kb e st q Gamma rho. SetTheory S /\ source_callsSound S cval env phi r /\
   source_nestPos r env ctx fuel prog d kb e st=INR q /\
   source_iotaGood S cval env phi d Gamma rho e /\ GSat S cval env Gamma phi rho /\
   source_gradedTy S cval env phi rho(source_readAt d e) ==>
   source_iotaGood S cval env phi d Gamma rho(FST(SND q)) /\
   source_gradedTy S cval env phi rho(source_readAt d(FST(SND q))) /\
   interp S cval env(source_readAt d e)phi rho=interp S cval env(source_readAt d(FST(SND q)))phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_READER_TYPE_RED THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_NEST_POS_RED THEN
  MAP_EVERY EXISTS_TAC[`fuel:num`;`r:source_calls`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `kb:num`;`st:source_nest_state`] THEN ASM_REWRITE_TAC[]);;
let source_positivity_red_theorems = [
 "SOURCE_NEST_POS_RED",SOURCE_NEST_POS_RED;
 "SOURCE_NEST_POS_TYPE_READING",SOURCE_NEST_POS_TYPE_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE POSITIVITY RED VERIFIED] %s\n%!" name)source_positivity_red_theorems;;
