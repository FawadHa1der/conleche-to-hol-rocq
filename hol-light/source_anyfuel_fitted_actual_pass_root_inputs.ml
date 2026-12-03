(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_fitted_actual_root_hpredecessor;;
open Source_anyfuel_full_decl_scope;;
open Source_anyfuel_prefix;;
open Source_block_bindings;;
open Source_block_context_resolution;;
open Source_block_crest;;
open Source_block_decl_scope;;
open Source_constants;;
open Source_declaration_checks;;
open Source_eta_names_block;;
open Source_fitted_actual_parameter_prefix;;
open Source_fitted_actual_pass_parameter_fit;;
open Source_fitted_actual_root_readback;;
open Source_member_holes;;
open Source_nest_records;;
open Source_pass_ambient_candidate_context;;
open Source_recorded_lfp_data;;
open Source_recursive_frame_shift;;
open Source_retained_variable_context;;
open Source_root_readback_identity;;
open Source_stored_lfp_data;;
open Source_value_scope;;

let source_anyfuel_actual_pass_root_trace label goal =
 Printf.printf "[ACTUAL PASS ROOT INPUT STEP] %s\n%!" label; ALL_TAC goal;;

let source_anyfuel_actual_pass_root_accept goal =
 try FIRST_ASSUM ACCEPT_TAC goal with Failure msg ->
  Printf.printf "[ACTUAL PASS ROOT INPUT RESIDUAL] %s\n%!" (string_of_term(snd goal));failwith msg;;

let SOURCE_ANYFUEL_ACTUAL_PASS_ROOT_INPUTS = prove
 (`!S priorval cval. !oldCalls:source_calls. !declarations pins fe r p isRec q ctx holes iws outs D next genEnv phi rootPhi g prefix baseRho initial.
   SetTheory S /\ GradedEnvModel S(source_flattenEnv fe)priorval /\
   (!psi. source_callsSound S priorval(source_flattenEnv fe)psi r) /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_anyFuelPrefix declarations pins fe /\
   source_checkBlockPass r fe p isRec=INR q /\
   source_blockNestCtx(source_passShape q)(source_passFormers q)
    (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,holes) /\
   D=source_recordedLfpData S priorval(source_flattenEnv fe)ctx iws(source_passShape q)outs /\
   cval=source_recordedFormerReadings S priorval(source_flattenEnv fe)ctx iws
    (source_passShape q)outs(source_passFormers q) /\
   source_generationReady g /\ source_genParams g=source_ctxParams ctx /\
   source_lfpFormerRecord S D genEnv next /\ source_lfpConstructorDomains S D genEnv /\
   source_lfpCtorSyntax D genEnv /\ source_lfpCtorResults D genEnv /\
   source_retainedNames priorval(source_flattenEnv fe)next genEnv /\
   source_retainedNames cval(source_flattenEnv(source_passEnv q))next genEnv /\
   source_spineFit S next genEnv phi baseRho(source_readFields 0(source_genPrefix g))prefix /\
   rootPhi=Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)) /\
   initial=source_consValues(source_take(LENGTH(source_ctxParams ctx))prefix)baseRho ==>
   LENGTH(prefix:V list)=LENGTH(source_genPrefix g) /\
   LENGTH(source_genPrefix g)=LENGTH(source_ctxParams ctx)+LENGTH(source_genSlots g) /\
   source_lfpParamSat S D rootPhi initial /\
   source_lfpLevel D rootPhi=Level_eval phi(source_ctxSort ctx) /\
   initial=source_consValues(MAP(\a. interp S cval(source_flattenEnv(source_passEnv q))
     (source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix baseRho))(source_ctxParams ctx))
     (source_dropFrame(LENGTH(source_genPrefix g))(source_consValues prefix baseRho)) /\
   source_posReadback S cval(source_flattenEnv(source_passEnv q))phi ctx[](LENGTH(source_genPrefix g))
    (source_consValues prefix baseRho)=source_lfpFrame S D rootPhi initial(source_lfpCarrier S D rootPhi initial) /\
   GSat S cval(source_flattenEnv(source_passEnv q))(source_variableContext(APPEND(source_ctxParams ctx)holes))phi
    (source_posReadback S cval(source_flattenEnv(source_passEnv q))phi ctx[](LENGTH(source_genPrefix g))
      (source_consValues prefix baseRho)) /\
   GSat S cval(source_flattenEnv(source_passEnv q))(source_variableContext(source_ctxParams ctx))phi
    (source_dropFrame(LENGTH(source_genSlots g))(source_consValues prefix baseRho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  source_anyfuel_actual_pass_root_trace "accepted-metadata" THEN
  MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_BLOCK_PASS_CTOR_RUN []) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(X_CHOOSE_THEN `formerEnv:kenv` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `source_checkBlockInds r(source_flattenEnv fe)p isRec=
    INR(source_flattenEnv(source_passEnv q),source_passFormers q,source_passShape q)` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_envScoped(source_flattenEnv fe)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ANYFUEL_ACCEPTED_FOLD_DECL_SCOPE THEN
    MAP_EVERY EXISTS_TAC[`declarations:kdeclaration list`;`oldCalls:source_calls`;`pins:nat_pin_set list`] THEN
    FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_envScoped(source_flattenEnv(source_passEnv q)) /\
    ALL(\cv. source_closedWithParams(cv_lparams cv)(cv_type cv))(source_passFormers q)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_CHECK_BLOCK_INDS_DECL_SCOPE THEN
      MAP_EVERY EXISTS_TAC[`r:source_calls`;`source_flattenEnv fe`;`p:source_block_shape`;`isRec:bool`;
       `source_passFormers q`;`source_passShape q`] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC SOURCE_CHECKED_FORMERS_DECL_SCOPE THEN
      MAP_EVERY EXISTS_TAC[`r:source_calls`;`source_flattenEnv fe`;`p:source_block_shape`;`isRec:bool`;
       `source_flattenEnv(source_passEnv q)`;`source_passShape q`] THEN FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  source_anyfuel_actual_pass_root_trace "actual-bindings" THEN
  SUBGOAL_THEN `source_boundVariables(APPEND(source_ctxParams ctx)holes)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_NEST_BINDINGS THEN
    MAP_EVERY EXISTS_TAC[`source_passShape q`;`source_passFormers q`;`Env_find(source_flattenEnv(source_passEnv q))`] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `ALL(\cv. source_closedWithParams(cv_lparams cv)(cv_type cv))(source_passFormers q)` THEN
      REWRITE_TAC[GSYM ALL_MEM;SOURCE_CLOSED_WITH_PARAMS] THEN MESON_TAC[];
      UNDISCH_TAC `source_envScoped(source_flattenEnv(source_passEnv q))` THEN
      REWRITE_TAC[SOURCE_ENV_SCOPED;SOURCE_CONSTANT_SCOPED;SOURCE_CLOSED_WITH_PARAMS] THEN MESON_TAC[toConstantVal];
      FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxFind ctx=Env_find(source_flattenEnv(source_passEnv q)) /\
    source_nestHoles ctx=SOME holes` STRIP_ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[SOURCE_BLOCK_NEST_CONTEXT_RUN](ASSUME
     `source_blockNestCtx(source_passShape q)(source_passFormers q)
      (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,holes)`)) THEN
    REWRITE_TAC[SOURCE_CTXFIND] THEN MESON_TAC[SOURCE_CTXFIND];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_resolved(source_flattenEnv(source_passEnv q)))(source_ctxNames ctx)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_HOLE_NAMES_RESOLVED THEN EXISTS_TAC `holes:kexpr list` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_boundVariables(source_ctxParams ctx)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BOUND_VARIABLE_PREFIX THEN EXISTS_TAC `holes:kexpr list` THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(source_anyfuel_actual_root_hpred_spec Source_block_crest.SOURCE_BLOCK_CONTEXT_GEOMETRY
   ["p",`source_passShape q`;"cvs",`source_passFormers q`;
    "find",`Env_find(source_flattenEnv(source_passEnv q))`;"hs",`holes:kexpr list`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  source_anyfuel_actual_pass_root_trace "parameter-prefix" THEN
  MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_ACTUAL_PARAMETER_PREFIX_FIT
   ["cval",`next:kname->(kname->num)->V`;"env",`genEnv:kenv`;"rho",`baseRho:num->V`;"vars",`source_ctxParams ctx`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_pass_root_accept;STRIP_TAC] THEN
  source_anyfuel_actual_pass_root_trace "frozen-fit" THEN
  MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_ACTUAL_PASS_FITTED_PARAMETERS []) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_pass_root_accept;STRIP_TAC] THEN
  SUBGOAL_THEN `source_dropFrame(LENGTH(source_genPrefix g))(source_consValues prefix baseRho)=baseRho` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME `LENGTH(prefix:V list)=LENGTH(source_genPrefix g)`);SOURCE_DROP_FRAME_CONS];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpNames D=source_ctxNames ctx /\ source_lfpLparams D=source_ctxLps ctx /\
    source_lfpMembers D=LENGTH(source_ctxNames ctx)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_NAMES;SOURCE_LFP_LPARAMS;SOURCE_LFP_MEMBERS];ALL_TAC] THEN
  source_anyfuel_actual_pass_root_trace "old-readings" THEN
  SUBGOAL_THEN `MAP(\a. interp S cval(source_flattenEnv(source_passEnv q))
    (source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix baseRho))(source_ctxParams ctx)=
    source_take(LENGTH(source_ctxParams ctx))prefix` ASSUME_TAC THENL
   [MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_BOUND_PARAMETER_VALUES
     ["ds",`source_ctxParams ctx`;"env",`source_flattenEnv(source_passEnv q)`;
      "d",`LENGTH(source_genPrefix g)`;"rho",`source_consValues(prefix:V list)baseRho`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
    MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_BOUND_PARAMETER_VALUES
     ["ds",`source_ctxParams ctx`;"cval",`next:kname->(kname->num)->V`;"env",`genEnv:kenv`;
      "d",`LENGTH(source_genPrefix g)`;"rho",`source_consValues(prefix:V list)baseRho`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ASM_MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpParamSat S D rootPhi initial` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpLevel D rootPhi=Level_eval phi(source_ctxSort ctx)` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  source_anyfuel_actual_pass_root_trace "root-readback" THEN
  SUBGOAL_THEN `source_posReadback S cval(source_flattenEnv(source_passEnv q))phi ctx[](LENGTH(source_genPrefix g))
    (source_consValues prefix baseRho)=source_lfpFrame S D rootPhi initial(source_lfpCarrier S D rootPhi initial)` ASSUME_TAC THENL
   [MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_ACTUAL_ROOT_READBACK_FITTED
     ["cval",`next:kname->(kname->num)->V`;"env",`genEnv:kenv`;"dt",`LENGTH(source_genPrefix g)`;
      "target",`source_consValues(prefix:V list)baseRho`;"values",`source_take(LENGTH(source_ctxParams ctx))(prefix:V list)`]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST[source_anyfuel_actual_pass_root_accept;ASM_MESON_TAC[]];DISCH_TAC] THEN
    MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_ACTUAL_ROOT_READBACK_RETAINED
     ["env",`source_flattenEnv(source_passEnv q)`;"out",`genEnv:kenv`;"dt",`LENGTH(source_genPrefix g)`;
      "target",`source_consValues(prefix:V list)baseRho`]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_pass_root_accept;ASM_MESON_TAC[]];ALL_TAC] THEN
  source_anyfuel_actual_pass_root_trace "root-context" THEN
  SUBGOAL_THEN `GSat S cval(source_flattenEnv(source_passEnv q))
    (source_variableContext(APPEND(source_ctxParams ctx)holes))phi
    (source_lfpFrame S D rootPhi initial(source_lfpCarrier S D rootPhi initial))` ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF;
     GSYM(ASSUME `D=source_recordedLfpData S priorval(source_flattenEnv fe)ctx iws(source_passShape q)outs`);
     GSYM(ASSUME `cval=source_recordedFormerReadings S priorval(source_flattenEnv fe)ctx iws
      (source_passShape q)outs(source_passFormers q)`)]
     (source_anyfuel_actual_root_hpred_spec SOURCE_PASS_AMBIENT_CANDIDATE_CONTEXT
      ["hs",`holes:kexpr list`;"X",`source_lfpCarrier S D rootPhi initial`])) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST[source_anyfuel_actual_pass_root_accept;
     MATCH_MP_TAC SOURCE_LFP_CARRIER_TYPED THEN FIRST_ASSUM ACCEPT_TAC];DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  source_anyfuel_actual_pass_root_trace "parameter-context" THEN
  SUBGOAL_THEN `GSat S cval(source_flattenEnv(source_passEnv q))(source_variableContext(source_ctxParams ctx))phi initial` ASSUME_TAC THENL
   [MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_VARIABLE_CONTEXT_PREFIX_GSAT
     ["vars",`source_ctxParams ctx`;"extra",`holes:kexpr list`;"env",`source_flattenEnv(source_passEnv q)`;
      "rho",`source_lfpFrame S D rootPhi initial(source_lfpCarrier S D rootPhi initial)`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `LENGTH(holes:kexpr list)=LENGTH(source_memberHoles S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
      rootPhi initial(source_lfpMembers D)(source_lfpIndices D)(source_lfpIndexLevel D rootPhi)
      (source_lfpCarrier S D rootPhi initial))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[SOURCE_MEMBER_HOLES_LENGTH];ALL_TAC] THEN
    REWRITE_TAC[SOURCE_LFP_FRAME;
     ASSUME `LENGTH(holes:kexpr list)=LENGTH(source_memberHoles S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
      rootPhi initial(source_lfpMembers D)(source_lfpIndices D)(source_lfpIndexLevel D rootPhi)
      (source_lfpCarrier S D rootPhi initial))`;SOURCE_DROP_FRAME_CONS];ALL_TAC] THEN
  REPEAT CONJ_TAC THEN FIRST[source_anyfuel_actual_pass_root_accept;ASM_MESON_TAC[]]);;
let source_anyfuel_fitted_actual_pass_root_inputs_theorems=[
 "SOURCE_ANYFUEL_ACTUAL_PASS_ROOT_INPUTS",SOURCE_ANYFUEL_ACTUAL_PASS_ROOT_INPUTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_fitted_actual_pass_root_inputs_theorems;;
