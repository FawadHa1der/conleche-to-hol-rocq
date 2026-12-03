(* The actual block pass supplies the former-installation run needed to
   type its recorded arbitrary candidate at the ambient valuation. *)
open Con_leche;;
open Source_recorded_ambient_candidate_context;;
open Source_eta_names_block;;
let SOURCE_PASS_AMBIENT_CANDIDATE_CONTEXT = prove
 (`!S priorval fe p isRec q r ctx hs iws outs phi rootPhi initial X.
   let D=source_recordedLfpData S priorval(source_flattenEnv fe)ctx iws(source_passShape q)outs in
   SetTheory S /\ GradedEnvModel S(source_flattenEnv fe)priorval /\
   (!psi. source_callsSound S priorval(source_flattenEnv fe)psi r) /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_checkBlockPass r fe p isRec=INR q /\
   source_blockNestCtx(source_passShape q)(source_passFormers q)
    (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,hs) /\
   rootPhi=Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)) /\
   source_lfpParamSat S D rootPhi initial /\
   c_inTupleSpace(st_core S)(source_lfpLevel D rootPhi)(source_lfpWidth D)
    (source_lfpIndexSpace S D rootPhi initial)X ==>
   GSat S(source_recordedFormerReadings S priorval(source_flattenEnv fe)ctx iws
      (source_passShape q)outs(source_passFormers q))(source_flattenEnv(source_passEnv q))
    (source_variableContext(APPEND(source_ctxParams ctx)hs))phi
    (source_lfpFrame S D rootPhi initial X)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
   SOURCE_BLOCK_PASS_CTOR_RUN) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(X_CHOOSE_THEN `out:kenv` STRIP_ASSUME_TAC)] THEN
  MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF;
   GSYM(ASSUME `source_flattenEnv(source_passEnv q)=out`)]
   (SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`source_flattenEnv fe`;`r:source_calls`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`source_passFormers q`;`source_passShape q`;
    `ctx:source_nest_ctx`;`hs:kexpr list`;`iws:(kname->num)->num->num`;
    `outs:((source_nest_kind list#kexpr)list)list`;`phi:kname->num`;`rootPhi:kname->num`;
    `initial:num->V`;`X:num->V`]SOURCE_RECORDED_AMBIENT_CANDIDATE_CONTEXT)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[ASSUME `source_flattenEnv(source_passEnv q)=out`] THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN ACCEPT_TAC]);;
let source_pass_ambient_candidate_context_theorems=[
 "SOURCE_PASS_AMBIENT_CANDIDATE_CONTEXT",SOURCE_PASS_AMBIENT_CANDIDATE_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PASS AMBIENT CANDIDATE CONTEXT VERIFIED] %s\n%!" name)source_pass_ambient_candidate_context_theorems;;
