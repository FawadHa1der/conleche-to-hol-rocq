(* A successful nonrecursive source block constructs and appends its
   persistent former presentation.  The first former, operator core and
   frozen interpretation transfer are all derived, not caller witnesses. *)
open Con_leche;;
open Source_recorded_lfp_state;;
open Source_accepted_stored_lfp;;
let SOURCE_ACCEPTED_NONRECURSIVE_LFP_STATE = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode outs st iws blocks.
   SetTheory S /\ source_builtinState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_lfpFormerState S(source_flattenEnv base)cval blocks /\ source_blockLevelParams p /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_checkAbsCtorSortsAll(source_core mode)out ctx css outs=INR T ==>
   source_lfpFormerState S out(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)
    (APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?first. source_nthOption(cvs:constant_val list)0=SOME first`
   (X_CHOOSE_THEN `first:constant_val` ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_STORED_FIRST];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpCore S(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)`
   ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;
     `base:source_full_env`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;
     `ctx:source_nest_ctx`;`hs:kexpr list`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;
     `mode:source_mode`;`outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`;
     `iws:(kname->num)->num->num`;`first:constant_val`]SOURCE_ACCEPTED_NONRECURSIVE_LFP_CORE) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_RECORDED_LFP_FORMER_STATE THEN
  MAP_EVERY EXISTS_TAC[`source_core mode`;`p:source_block_shape`;`isRec:bool`;`hs:kexpr list`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BUILTIN_STATE];
    ASM_MESON_TAC[SOURCE_BUILTIN_STATE_CORE]]);;
let source_accepted_lfp_state_theorems=[
 "SOURCE_ACCEPTED_NONRECURSIVE_LFP_STATE",SOURCE_ACCEPTED_NONRECURSIVE_LFP_STATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED LFP STATE VERIFIED] %s\n%!" name)source_accepted_lfp_state_theorems;;
