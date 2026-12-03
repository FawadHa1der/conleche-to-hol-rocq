(* The executed former installation types every admissible root candidate
   at the ambient syntax valuation. Its values and packing remain exactly
   those selected at the declared root valuation. *)
open Con_leche;;
open Source_former_context_transfer;;
open Source_accepted_context_levels;;
let SOURCE_INSTALLED_FORMER_AMBIENT_CONTEXT = prove
 (`!S cval env phi rootPhi r p isRec out cvs p1 first ctx hs base values iws X readings fields results.
   SetTheory S /\ GradedEnvModel S env cval /\ (!psi. source_callsSound S cval env psi r) /\
   source_blockLevelParams p /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_nthOption cvs 0=SOME first /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   rootPhi=Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)) /\
   source_spineFit S cval env rootPhi base(source_formerParameters(source_bs_nP p)first)values /\
   c_inTupleSpace(st_core S)(Level_eval rootPhi(source_ctxSort ctx))(LENGTH(source_ctxNames ctx))
    (source_acceptedIndexSpace S cval env rootPhi ctx base values iws)X ==>
   GSat S(source_acceptedFormerReadings S cval env ctx readings fields results cvs)out
    (source_variableContext(APPEND(source_ctxParams ctx)hs))phi
    (source_acceptedFrame S cval env rootPhi ctx base values iws X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
   `cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`S:st_ops`;
   `source_acceptedFormerReadings S cval env ctx readings fields results cvs`;`out:kenv`;`phi:kname->num`;
   `rootPhi:kname->num`;`source_acceptedFrame S cval env rootPhi ctx base values iws X`]
   SOURCE_ACCEPTED_ROOT_GSAT_LEVELS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(fun th->REWRITE_TAC[th])] THEN
  MATCH_MP_TAC SOURCE_INSTALLED_FORMER_CANDIDATE_CONTEXT THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`p1:source_block_shape`;`first:constant_val`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_former_ambient_candidate_context_theorems=[
 "SOURCE_INSTALLED_FORMER_AMBIENT_CONTEXT",SOURCE_INSTALLED_FORMER_AMBIENT_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FORMER AMBIENT CANDIDATE CONTEXT VERIFIED] %s\n%!" name)source_former_ambient_candidate_context_theorems;;
