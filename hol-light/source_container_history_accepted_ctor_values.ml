(* Actual accepted former and constructor stages construct the persistent
   constructor computation law; semantic comparison services come from
   those installed stages rather than an assumed constructor-value oracle. *)
open Con_leche;;
open Source_container_history_services;;
open Source_block_shape;;
open Source_ctor_model_fold;;
open Source_container_history_accepted_operator_bounds;;
open Source_container_history_state;;
open Source_container_history_state;;
open Source_container_history_accepted_recursive_installed_state;;
open Source_checked_ctor_values;;
open Source_container_history_recursive_formers;;
open Source_recorded_former_context;;
let SOURCE_CONTAINER_HISTORY_ACCEPTED_LFP_CTOR_VALUES = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode outs st iws.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_nameNodup(source_memberNames p) /\ source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockLevelParams p /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   source_lfpCtorValues S(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)
    (source_recordedCtorReadings S cval(source_flattenEnv base)
      (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out ctx iws p1 outs)
    (source_consBlockCtors(source_bs_nP p1)css out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedEnvModel S(source_flattenEnv base)cval /\
    (!phi. source_callsSound S cval(source_flattenEnv base)phi(source_core mode))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE;SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE;SOURCE_CONTAINER_HISTORY_STATE_CORE;SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE_CORE];ALL_TAC] THEN
  SUBGOAL_THEN `source_containerAvailableHistoryState S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CONTAINER_HISTORY_ACTUAL_FORMERS_STATE THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`source_core mode`;`pins:nat_pin_set list`;`p:source_block_shape`;`isRec:bool`;
      `hs:kexpr list`;`source_core mode`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;
      `mode:source_mode`;`st:source_nest_state`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `GradedTransfer S cval(source_flattenEnv base)
    (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv base`;`source_core mode`;
      `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;
      `ctx:source_nest_ctx`;`hs:kexpr list`;`iws:(kname->num)->num->num`;`outs:((source_nest_kind list#kexpr)list)list`]
      SOURCE_RECORDED_FORMERS_TRANSFER) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `css=MAP source_ms_ctors(source_bs_members p1)` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_ROWS_EXACT];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_BLOCK_CTORS_FLAT;GSYM SOURCE_BLOCK_ALL_CTORS] THEN
  MATCH_MP_TAC SOURCE_CHECKED_RECORDED_CTOR_VALUES THEN
  MAP_EVERY EXISTS_TAC[`source_core mode`;`p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE_CORE;SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE_CORE]);;
let source_container_history_accepted_ctor_values_theorems=["SOURCE_CONTAINER_HISTORY_ACCEPTED_LFP_CTOR_VALUES",SOURCE_CONTAINER_HISTORY_ACCEPTED_LFP_CTOR_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED CTOR VALUES VERIFIED] %s\n%!" name)source_container_history_accepted_ctor_values_theorems;;
