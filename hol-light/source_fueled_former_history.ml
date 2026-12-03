(* Arbitrary-fuel variant; syntactic prefix shape is derived by the actual
   mixed-fuel run induction. The original fixed-fuel source is unchanged. *)
(* Actual recursive and nonrecursive former models provide every service of the actual
   source checker before constructors and generated recursors are installed. *)
open Con_leche;;
open Source_nonrecursive_former_install;;
open Source_container_recursive_former_history;;
open Source_fueled_core;;
open Source_fueled_scopes;;
open Source_container_history_services;;
open Source_accepted_former_model;;
open Source_block_decl_scope;;
open Source_former_native_install;;
open Source_fueled_nonrecursive_formers;;
open Source_fueled_former_structure;;
open Source_container_accepted_former_history;;
open Source_accepted_former_available;;
open Source_former_runtime_shape;;
open Source_container_history_state;;
let SOURCE_FUELED_ACTUAL_FORMERS_HISTORY = prove
 (`!S cval r base p isRec out cvs p1 ctx hs cr css sorts mode fuel outs st iws.
   SetTheory S /\ source_containerAvailableHistoryState S cval(source_flattenEnv base) /\
   (!phi. source_callsSound S cval(source_flattenEnv base)phi r) /\
   source_fueledPrefixShape base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode fuel)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   source_containerAvailableHistoryState S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedEnvModel S(source_flattenEnv base)cval /\ source_envScoped(source_flattenEnv base) /\
    source_natCertified S cval(source_flattenEnv base) /\ source_wfCertified S cval(source_flattenEnv base) /\
    source_reduceInvariant S cval(source_flattenEnv base) /\ source_structureLaws S cval(source_flattenEnv base) /\
    source_containerRecursorHistoryState S cval(source_flattenEnv base) /\ source_natGuarded(source_flattenEnv base)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE];ALL_TAC] THEN
  SUBGOAL_THEN `GradedEnvModel S out(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv base`;`r:source_calls`;`p:source_block_shape`;
      `isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
      `iws:(kname->num)->num->num`;
      `source_boundedCtorFields(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))(\m. source_ms_ctors(source_blockMemberAt p1 m))(\m. source_getDefault outs m[])`;
      `source_boundedCtorResults(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))(\m. source_ms_ctors(source_blockMemberAt p1 m))(\m. source_getDefault outs m[])`]SOURCE_ACCEPTED_FORMER_MODEL) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_natCertified S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out /\
    source_wfCertified S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS] THEN MATCH_MP_TAC SOURCE_ACCEPTED_FORMERS_NATIVE THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`p1:source_block_shape`;`hs:kexpr list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_containerRecursorHistoryState S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out /\
    source_reduceInvariant S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out /\ source_natGuarded out`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS] THEN MATCH_MP_TAC SOURCE_CONTAINER_ACCEPTED_FORMERS_HISTORY THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`p1:source_block_shape`;`hs:kexpr list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_structureLaws S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FUELED_ACTUAL_FORMERS_STRUCTURE THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;
      `hs:kexpr list`;`cr:source_calls`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`fuel:num`;`st:source_nest_state`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_runtimeIotaShape out` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`source_flattenEnv base`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
      `cvs:constant_val list`;`p1:source_block_shape`]SOURCE_CHECKED_FORMERS_RUNTIME_SHAPE) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE];ALL_TAC] THEN
  SUBGOAL_THEN `source_etaAvailableValues S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out`
    ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS] THEN
    MATCH_MP_TAC SOURCE_ACCEPTED_FORMERS_ETA_AVAILABLE THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`p1:source_block_shape`;`cr:source_calls`;
      `(css:((constant_val#num)list)list,sorts:((klevel list)list)list)`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE] THEN ASM_MESON_TAC[SOURCE_CHECK_BLOCK_INDS_DECL_SCOPE]);;
let SOURCE_FUELED_ACTUAL_FORMERS_HISTORY_CALLS = prove
 (`!S cval base p isRec out cvs p1 ctx hs css sorts mode fuel outs st iws.
   SetTheory S /\ source_containerAvailableHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_fueledPrefixShape base /\
   source_checkBlockInds(source_pureKnot mode fuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_pureKnot mode fuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode fuel)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   !phi. source_callsSound S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out phi(source_pureKnot mode fuel)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!phi. source_callsSound S cval(source_flattenEnv base)phi(source_pureKnot mode fuel)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FUELED_AVAILABLE_HISTORY_CALLS];ALL_TAC] THEN
  SUBGOAL_THEN `source_containerAvailableHistoryState S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FUELED_ACTUAL_FORMERS_HISTORY THEN
    MAP_EVERY EXISTS_TAC[`source_pureKnot mode fuel`;`p:source_block_shape`;`isRec:bool`;
      `hs:kexpr list`;`source_pureKnot mode fuel`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`fuel:num`;`st:source_nest_state`] THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[SOURCE_FUELED_AVAILABLE_HISTORY_CALLS]]);;
let source_fueled_former_history_theorems=[
 "SOURCE_FUELED_ACTUAL_FORMERS_HISTORY",SOURCE_FUELED_ACTUAL_FORMERS_HISTORY;
 "SOURCE_FUELED_ACTUAL_FORMERS_HISTORY_CALLS",SOURCE_FUELED_ACTUAL_FORMERS_HISTORY_CALLS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FUELED RECURSIVE FORMER HISTORY VERIFIED] %s\n%!" name)source_fueled_former_history_theorems;;
