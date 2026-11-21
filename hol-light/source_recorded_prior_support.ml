(* Installing the current block's formers preserves the already constructed
   records and exact constructor metadata used by the recursive field walk. *)
open Con_leche;;
open Source_stored_prior_records;;
open Source_recorded_former_context;;
open Source_resolution_fields;;
open Source_stored_ctor_syntax_state;;
open Source_stored_ctor_return_guards;;
open Source_stored_ctor_results;;
let SOURCE_RECORDED_PRIOR_SUPPORT = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws outs blocks.
   SetTheory S /\ GradedEnvModel S env cval /\ (!phi. source_callsSound S cval env phi r) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_lfpStoredRecords S env cval blocks /\ source_lfpCtorSyntaxCoverage env blocks /\
   source_lfpCtorReturnGuardCoverage env blocks /\ source_lfpCtorResultCoverage env blocks ==>
   source_lfpStoredRecords S out(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)blocks /\
   source_lfpCtorSyntaxCoverage out blocks /\ source_lfpCtorReturnGuardCoverage out blocks /\
   source_lfpCtorResultCoverage out blocks /\ source_lookupGrowth env out /\
   source_retainedNames cval env(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out /\
   env_tables out=env_tables env`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedTransfer S cval env(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out`
   ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;
     `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;
     `ctx:source_nest_ctx`;`hs:kexpr list`;`iws:(kname->num)->num->num`;
     `outs:((source_nest_kind list#kexpr)list)list`]SOURCE_RECORDED_FORMERS_TRANSFER) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_retainedNames cval env(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out /\
    env_tables out=env_tables env` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS] THEN ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_RETAINED];ALL_TAC] THEN
  SUBGOAL_THEN `!n ci. Env_find env n=SOME ci ==> Env_find out n=SOME ci` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RETAINED_NAMES;SOURCE_RESOLVED;distinctness "option"];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_LOOKUP_GROWTH] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_STORED_RECORDS_EXTEND THEN MAP_EVERY EXISTS_TAC
     [`env:kenv`;`cval:kname->(kname->num)->V`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_LFP_CTOR_SYNTAX_COVERAGE_EXTEND THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE_EXTEND THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_LFP_CTOR_RESULT_COVERAGE_EXTEND THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[]]);;
let source_recorded_prior_support_theorems=["SOURCE_RECORDED_PRIOR_SUPPORT",SOURCE_RECORDED_PRIOR_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORDED PRIOR SUPPORT VERIFIED] %s\n%!" name)source_recorded_prior_support_theorems;;
