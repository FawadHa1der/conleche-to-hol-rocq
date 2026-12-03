(* The preceding accepted environment may contain earlier generated recursors.
   Its actual historical checker services are used throughout this proof. *)
(* Accepted constructor parameter comparisons preserve fitted values in
   both directions, including the direction used to fabricate eta terms. *)
open Con_leche;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_container_history_state;;
open Source_container_ctor_history_install;;
open Source_accepted_candidate;;
open Source_container_history_state;;
open Source_ctor_accepted_calls;;
open Source_ctor_parameter_transport;;
open Source_container_history_nonrecursive_formers;;
open Source_recorded_former_context;;
let SOURCE_CONTAINER_HISTORY_NONRECURSIVE_CTOR_PARAMETER_EQUIV = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode allouts rootst iws first m j cv nf phi rho values.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(allouts,rootst) /\
   source_checkAbsCtorSortsAll(source_core mode)out ctx css allouts=INR T /\ source_nthOption cvs 0=SOME first /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_ms_ctors(source_blockMemberAt p1 m))j=SOME(cv,nf) ==>
   (source_spineFit S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out phi rho
    (source_formerParameters(source_ctxNumParams ctx)cv)values <=>
   source_spineFit S cval(source_flattenEnv base)phi rho(source_formerParameters(source_bs_nP p)first)values)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedEnvModel S(source_flattenEnv base)cval /\
    (!psi. source_callsSound S cval(source_flattenEnv base)psi(source_core mode))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE;SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE;SOURCE_CONTAINER_HISTORY_STATE_CORE;SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE_CORE];ALL_TAC] THEN
  SUBGOAL_THEN `!psi. source_callsSound S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out psi(source_core mode)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CONTAINER_HISTORY_NONRECURSIVE_FORMERS_STATE_CORE THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`pins:nat_pin_set list`;`p:source_block_shape`;`isRec:bool`;`hs:kexpr list`;
      `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`rootst:source_nest_state`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `GradedTransfer S cval(source_flattenEnv base)
    (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv base`;`source_core mode`;`p:source_block_shape`;
      `isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
      `iws:(kname->num)->num->num`;`allouts:((source_nest_kind list#kexpr)list)list`]SOURCE_RECORDED_FORMERS_TRANSFER) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`source_core mode`;`source_flattenEnv base`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;
    `p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`css:((constant_val#num)list)list`;
    `sorts:((klevel list)list)list`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`]SOURCE_ACCEPTED_CTOR_CALL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cvTa:constant_val`(X_CHOOSE_THEN `checked:constant_val#klevel list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_ctxNumParams ctx=source_bs_nP p` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_LAYOUT];ALL_TAC] THEN
  REWRITE_TAC[ASSUME `source_ctxNumParams ctx=source_bs_nP p`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `source_ctxNumParams ctx=source_bs_nP p`]) THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv base`;
    `source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs`;`out:kenv`;`phi:kname->num`;
    `source_core mode`;`source_core mode`;`p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`;`p1:source_block_shape`;
    `first:constant_val`;`cvTa:constant_val`;`cv_name(source_ms_cvT(source_blockMemberAt p1 m))`;`source_ctxLps ctx`;
    `LENGTH(source_contextIndices ctx m)`;`source_bs_resSort p1`;`source_bs_isProp p1`;`source_bs_large p1`;
    `cv:constant_val`;`nf:num`;`checked:constant_val#klevel list`;`rho:num->V`;`values:V list`]SOURCE_CTOR_PARAMETERS_TO_FIRST) THEN
  ASM_REWRITE_TAC[]);;
let source_container_history_ctor_accepted_parameter_equiv_theorems=["SOURCE_CONTAINER_HISTORY_NONRECURSIVE_CTOR_PARAMETER_EQUIV",SOURCE_CONTAINER_HISTORY_NONRECURSIVE_CTOR_PARAMETER_EQUIV];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CTOR ACCEPTED PARAMETER EQUIV VERIFIED] %s\n%!" name)source_container_history_ctor_accepted_parameter_equiv_theorems;;
