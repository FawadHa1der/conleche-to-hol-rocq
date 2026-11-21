(* The accepted current block admits the relation used by finite support
   before its own carrier is constructed. Only the old model is needed. *)
open Con_leche;;
open Source_root_candidate_occurrences;;
open Source_nested_telescope_context;;
open Source_former_context_transfer;;
open Source_nonrecursive_former_install;;
let SOURCE_ROOT_CANDIDATE_RELATION = prove
 (`!S cval env phi params iws r p isRec out cvs p1 ctx hs.
   SetTheory S /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_nameNodup(source_memberNames p) /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) ==>
   source_nestedRelationFrame S ctx(Level_eval phi(source_ctxSort ctx))[](source_hiAt ctx 0)
    (source_candidateRel S cval env phi params(Level_eval phi(source_ctxSort ctx))
      (LENGTH(source_ctxNames ctx))(source_contextIndices ctx)iws
      (\m. source_fieldTower S cval env phi params(iws m)(source_contextIndices ctx m)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_closedOccurrence ctx [](source_hiAt ctx 0)=
    source_memberOccurrence(LENGTH(source_ctxNames ctx))(source_contextIndices ctx)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_CANDIDATE_OCCURRENCE THEN MAP_EVERY EXISTS_TAC
     [`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;
      `p1:source_block_shape`;`hs:kexpr list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_NESTED_RELATION_FRAME;LENGTH;LE_REFL] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_AGREES_OFF;SOURCE_CANDIDATE_REL] THEN
    MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho':num->V`] THEN
    DISCH_THEN(X_CHOOSE_THEN `X:num->V`(X_CHOOSE_THEN `Y:num->V` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[SOURCE_CANDIDATE_FRAME;SOURCE_HI_AT;ADD_CLAUSES] THEN
    MATCH_MP_TAC SOURCE_PUSHED_HOLES_AGREE THEN REWRITE_TAC[SOURCE_MEMBER_HOLES_LENGTH];
    DISCH_TAC THEN MATCH_MP_TAC SOURCE_CANDIDATE_REL_POINT_FREE THEN ASM_REWRITE_TAC[];
    MESON_TAC[SOURCE_CANDIDATE_REL_SYMM];
    MESON_TAC[SOURCE_CANDIDATE_REL_LEFT_REFL]]);;
let SOURCE_INSTALLED_ROOT_RELATED_CONTEXT = prove
 (`!S cval env phi r p isRec out cvs p1 first ctx hs base values iws outs.
   SetTheory S /\ GradedEnvModel S env cval /\ (!psi. source_callsSound S cval env psi r) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_nthOption cvs 0=SOME first /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_spineFit S cval env phi base(source_formerParameters(source_bs_nP p)first)values ==>
   !rho rho'. source_candidateRel S cval env phi(source_consValues values base)
     (Level_eval phi(source_ctxSort ctx))(LENGTH(source_ctxNames ctx))(source_contextIndices ctx)(iws phi)
     (source_acceptedIndexSpace S cval env phi ctx base values(iws phi))rho rho' ==>
    GSat S(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out
      (source_variableContext(APPEND(source_ctxParams ctx)hs))phi rho /\
    GSat S(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out
      (source_variableContext(APPEND(source_ctxParams ctx)hs))phi rho'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho':num->V`] THEN
  REWRITE_TAC[SOURCE_CANDIDATE_REL] THEN
  DISCH_THEN(X_CHOOSE_THEN `X:num->V`(X_CHOOSE_THEN `Y:num->V` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_CANDIDATE_FRAME;GSYM SOURCE_ACCEPTED_FRAME;SOURCE_RECORDED_FORMER_READINGS] THEN
  CONJ_TAC THEN MATCH_MP_TAC SOURCE_INSTALLED_FORMER_CANDIDATE_CONTEXT THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`p1:source_block_shape`;`first:constant_val`] THEN
  ASM_REWRITE_TAC[]);;
let source_root_candidate_frame_theorems=[
 "SOURCE_ROOT_CANDIDATE_RELATION",SOURCE_ROOT_CANDIDATE_RELATION;
 "SOURCE_INSTALLED_ROOT_RELATED_CONTEXT",SOURCE_INSTALLED_ROOT_RELATED_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ROOT CANDIDATE FRAME VERIFIED] %s\n%!" name)source_root_candidate_frame_theorems;;
