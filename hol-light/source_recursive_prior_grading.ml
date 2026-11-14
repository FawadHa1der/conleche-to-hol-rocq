(* The executed uniformity guard supplies the missing prior-name support,
   so actual candidate contexts give strong grading in the frozen model
   for the exact recorded fields of arbitrary recursive constructors. *)
open Con_leche;;
open Source_recursive_record_grading;;
open Source_accepted_recursive_support;;
open Source_recursive_candidate_context;;
let SOURCE_RECURSIVE_PRIOR_CANDIDATE_GRADING = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode outs st iws first phi rho values X.
   SetTheory S /\ source_builtinState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestUniform ctx css=INR T /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_nthOption cvs 0=SOME first /\
   source_spineFit S cval(source_flattenEnv base)phi rho(source_formerParameters(source_bs_nP p)first)values /\
   c_inTupleSpace(st_core S)(Level_eval phi(source_ctxSort ctx))(LENGTH(source_ctxNames ctx))
     (source_acceptedIndexSpace S cval(source_flattenEnv base)phi ctx rho values(iws phi))X ==>
   ALL2(ALL2(\c q.
     source_gradedTy S cval(source_flattenEnv base)phi
       (source_acceptedFrame S cval(source_flattenEnv base)phi ctx rho values(iws phi)X)
       (source_readAt(source_hiAt ctx 0)(SND q)) /\
     source_goodFields S cval(source_flattenEnv base)phi
       (source_acceptedFrame S cval(source_flattenEnv base)phi ctx rho values(iws phi)X)
       (source_readCtorFields(source_hiAt ctx 0)(SND c)(SND q))))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_RECURSIVE_ROOT_GRADED THEN
  MAP_EVERY EXISTS_TAC[`source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs`;`out:kenv`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS] THEN ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_RETAINED];
    ASM_MESON_TAC[SOURCE_BLOCK_INDS_TABLES];
    MATCH_MP_TAC(SPEC_ALL SOURCE_ACCEPTED_RECURSIVE_RECORD_SUPPORT) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(SPEC_ALL SOURCE_RECURSIVE_CANDIDATE_CONTEXT) THEN ASM_REWRITE_TAC[]]);;
let source_recursive_prior_grading_theorems = [
 "SOURCE_RECURSIVE_PRIOR_CANDIDATE_GRADING",SOURCE_RECURSIVE_PRIOR_CANDIDATE_GRADING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE PRIOR GRADING VERIFIED] %s\n%!" name)source_recursive_prior_grading_theorems;;
