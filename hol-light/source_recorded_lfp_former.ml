(* The named former assignment built by the accepted source stage is the
   value of the same retained datum, with no supplied value equation. *)
open Con_leche;;
open Source_stored_lfp_former;;
open Source_recorded_lfp_data;;
open Source_former_values;;
let SOURCE_RECORDED_LFP_NAMED = prove
 (`!S cval env ctx iws p outs m cv phi. source_contextFormer ctx m=cv ==>
   source_lfpNamedFormer S(source_recordedLfpData S cval env ctx iws p outs)m phi=
   source_namedFormer S cval env ctx cv iws(source_recordedFields ctx p outs)(source_recordedResults ctx p outs)m phi`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_LFP_NAMED_FORMER;SOURCE_RECORDED_LFP_CARRIER;
   SOURCE_NAMED_FORMER;SOURCE_CHECKED_FORMER_VALUE;SOURCE_CURRIED_FORMER;SOURCE_ACCEPTED_FORMER_AT] THEN
  ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_FROZENVALUES;SOURCE_LFP_FROZENENV;
   SOURCE_LFP_OWNPARAMS;SOURCE_LFP_INDICES;SOURCE_LFP_INDEXLEVEL]);;
let SOURCE_RECORDED_LFP_FORMER_VALUES = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws outs.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) ==>
   source_lfpFormerValues S(source_recordedLfpData S cval env ctx iws p1 outs)out
    (source_recordedFormerReadings S cval env ctx iws p1 outs cvs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MAP cv_name cvs=source_ctxNames ctx` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_NAMES;SOURCE_ACCEPTED_CONTEXT_LAYOUT];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LFP_FORMER_VALUES;CONJUNCT1(SPEC_ALL SOURCE_RECORDED_LFP_RAW)] THEN
  MAP_EVERY X_GEN_TAC[`m:num`;`n:kname`] THEN
  ONCE_REWRITE_TAC[GSYM(ASSUME `MAP cv_name cvs=source_ctxNames ctx`)] THEN
  REWRITE_TAC[SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_contextFormer ctx m=cv` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_POSITION;SOURCE_CONTEXT_FORMER_FOUND];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`cv:constant_val`;`source_blockCapsAt p1 m isRec`] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;
   `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;
   `hs:kexpr list`;`iws:(kname->num)->num->num`;`source_recordedFields ctx p1 outs`;
   `source_recordedResults ctx p1 outs`;`m:num`;`cv:constant_val`]SOURCE_ACCEPTED_FORMER_VALUE) THEN
  ASM_SIMP_TAC[SOURCE_RECORDED_LFP_NAMED] THEN
  REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS;SOURCE_RECORDED_FIELDS;SOURCE_RECORDED_RESULTS] THEN
  MESON_TAC[]);;
let source_recorded_lfp_former_theorems=[
 "SOURCE_RECORDED_LFP_NAMED",SOURCE_RECORDED_LFP_NAMED;
 "SOURCE_RECORDED_LFP_FORMER_VALUES",SOURCE_RECORDED_LFP_FORMER_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORDED LFP FORMER VERIFIED] %s\n%!" name)source_recorded_lfp_former_theorems;;
