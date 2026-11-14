(* The accepted former/constructor stages preserve prior frozen readings and
   append the actual new datum with the same original frozen environment.
   No carrier monotonicity or recursion restriction is used for this law. *)
open Con_leche;;
open Source_stored_lfp_names;;
open Source_ctor_retained_names;;
open Source_recorded_lfp_data;;
let SOURCE_ACCEPTED_LFP_NAME_COVERAGE = prove
 (`!S cval env r p isRec out cvs p1 cr css sorts ctx iws outs blocks.
   source_lfpNameCoverage env cval blocks /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) ==>
   source_lfpNameCoverage
    (source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out)
    (source_recordedCtorReadings S cval env(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out ctx iws p1 outs)
    (APPEND blocks[source_recordedLfpData S cval env ctx iws p1 outs])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_retainedNames cval env
    (source_recordedCtorReadings S cval env(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out ctx iws p1 outs)
    (source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_CTORS_PRIOR_NAMES THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`cr:source_calls`;
      `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_LFP_NAME_COVERAGE_APPEND THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_NAME_COVERAGE_EXTEND THEN
    MAP_EVERY EXISTS_TAC[`env:kenv`;`cval:kname->(kname->num)->V`] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_RAW]]);;
let source_accepted_lfp_names_theorems=[
 "SOURCE_ACCEPTED_LFP_NAME_COVERAGE",SOURCE_ACCEPTED_LFP_NAME_COVERAGE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED LFP NAMES VERIFIED] %s\n%!" name)source_accepted_lfp_names_theorems;;
