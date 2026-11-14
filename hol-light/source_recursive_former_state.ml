(* Actual recursive and nonrecursive former models provide every service of the actual
   source checker before constructors and generated recursors are installed. *)
open Con_leche;;
open Source_recursive_former_structure;;
open Source_accepted_former_builtin;;
let SOURCE_ACTUAL_FORMERS_STATE = prove
 (`!S cval ds r pins base p isRec out cvs p1 ctx hs cr css sorts mode outs st iws.
   SetTheory S /\ source_builtinState S cval(source_flattenEnv base) /\
   (!phi. source_callsSound S cval(source_flattenEnv base)phi r) /\
   source_checkFullFold r pins source_fullEmpty ds=INR base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   source_builtinState S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedEnvModel S(source_flattenEnv base)cval /\ source_envScoped(source_flattenEnv base) /\
    source_natCertified S cval(source_flattenEnv base) /\ source_wfCertified S cval(source_flattenEnv base) /\
    source_reduceInvariant S cval(source_flattenEnv base) /\ source_structureLaws S cval(source_flattenEnv base) /\
    source_builtinRecursors S cval(source_flattenEnv base) /\ source_natGuarded(source_flattenEnv base)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_BUILTIN_STATE];ALL_TAC] THEN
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
  SUBGOAL_THEN `source_builtinRecursors S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out /\
    source_reduceInvariant S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out /\ source_natGuarded out`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS] THEN MATCH_MP_TAC SOURCE_ACCEPTED_FORMERS_BUILTIN THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`p1:source_block_shape`;`hs:kexpr list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_structureLaws S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACTUAL_FORMERS_STRUCTURE THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`r:source_calls`;`pins:nat_pin_set list`;`p:source_block_shape`;`isRec:bool`;
      `hs:kexpr list`;`cr:source_calls`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`st:source_nest_state`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_BUILTIN_STATE] THEN ASM_MESON_TAC[SOURCE_CHECK_BLOCK_INDS_DECL_SCOPE]);;
let SOURCE_ACTUAL_FORMERS_CORE = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode outs st iws.
   SetTheory S /\ source_builtinState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   !phi. source_callsSound S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out phi(source_core mode)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!phi. source_callsSound S cval(source_flattenEnv base)phi(source_core mode)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BUILTIN_STATE_CORE];ALL_TAC] THEN
  SUBGOAL_THEN `source_builtinState S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACTUAL_FORMERS_STATE THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`source_core mode`;`pins:nat_pin_set list`;`p:source_block_shape`;`isRec:bool`;
      `hs:kexpr list`;`source_core mode`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`st:source_nest_state`] THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[SOURCE_BUILTIN_STATE_CORE]]);;
let source_recursive_former_state_theorems=[
 "SOURCE_ACTUAL_FORMERS_STATE",SOURCE_ACTUAL_FORMERS_STATE;
 "SOURCE_ACTUAL_FORMERS_CORE",SOURCE_ACTUAL_FORMERS_CORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE FORMER STATE VERIFIED] %s\n%!" name)source_recursive_former_state_theorems;;
