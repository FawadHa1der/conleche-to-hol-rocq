(* The semantic induction step follows every actual ordinary, Pi, active
   hole, and named-container branch of the fueled source checker. *)
open Con_leche;;
open Source_declaration_checks;;
open Source_nat_reduction;;
open Source_context;;
open Source_nest_records;;

open Source_container_nested_prior_container_field;;
open Source_stored_prior_records;;
open Source_resolution_syntax;;
open Source_nested_container_field;;
open Source_nested_variable_dispatch;;
open Source_nested_empty_relation;;
open Source_nested_variable_types;;
open Source_variable_type_context;;
open Source_nested_telescope_context;;
open Source_nested_field_leaves;;
open Source_nested_product_conclusion;;
open Source_container_recursive_cases;;
let SOURCE_CONTAINER_NESTED_PRIOR_SEMANTIC_STEP = prove
 (`!S cval env phi r ctx blocks fuel prog d kb e st q rel prior.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_whnfFrames r env /\
   GradedEnvModel S env cval /\ source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_lfpStoredRecords S env cval blocks /\ source_lfpPriorContainerCover prior env blocks /\
   source_lookupGrowth prior env /\ source_storedResolved prior env /\ source_resolutionCalls prior env r /\
   source_constsResolve prior e /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\ source_lfpFieldBoundCoverage S blocks /\
   source_keysAll(source_nestedKeyUsable S cval env phi ctx)st /\
   source_nestedRelationFrame S ctx(Level_eval phi(source_ctxSort ctx))prog d rel /\
   source_nestedVariableTypes S cval env phi rel d e /\
   (!prog' d' kb' rel' e' before qr. source_keysAll(source_nestedKeyUsable S cval env phi ctx)before /\ source_constsResolve prior e' /\
     source_nestedRelationFrame S ctx(Level_eval phi(source_ctxSort ctx))prog' d' rel' /\
     source_nestedVariableTypes S cval env phi rel' d' e' /\ source_nestPos r env ctx fuel prog' d' kb' e' before=INR qr ==>
     source_keysAll(source_nestedKeyUsable S cval env phi ctx)(SND(SND qr)) /\
     source_nestedFieldConclusion S cval env phi ctx(Level_eval phi(source_ctxSort ctx))prog' d'(FST(SND qr))
      (source_closedOccurrence ctx prog' d')rel') /\
   source_nestPos r env ctx(SUC fuel)prog d kb e st=INR q ==>
   source_nestedFieldConclusion S cval env phi ctx(Level_eval phi(source_ctxSort ctx))prog d(FST(SND q))
    (source_closedOccurrence ctx prog d)rel`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `?rho:num->V. ?rho':num->V. rel rho rho'` THENL
   [ALL_TAC;MATCH_MP_TAC SOURCE_NESTED_EMPTY_CONCLUSION THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `source_frame d e` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NESTED_NONEMPTY_FRAME];ALL_TAC] THEN
  SUBGOAL_THEN `source_hiAt ctx(LENGTH(prog:source_nest_hole list))<=d /\
    source_agreesOff rel(source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))) /\
    (~(Level_eval phi(source_ctxSort ctx)=0) ==> source_occPtFree S(source_closedOccurrence ctx prog d)rel)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NESTED_RELATION_FRAME];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestedVariableTypes S cval env phi rel d(FST(SND(q:source_nest_kind#(kexpr#source_nest_state))))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NESTED_VARIABLE_OUTPUT THEN MAP_EVERY EXISTS_TAC
     [`r:source_calls`;`ctx:source_nest_ctx`;`SUC fuel`;`prog:source_nest_hole list`;`kb:num`;`e:kexpr`;`st:source_nest_state`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_CASES_TAC `FST(q:source_nest_kind#(kexpr#source_nest_state))=SourceOrdinary` THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rel:(num->V)->(num->V)->bool`;
      `Level_eval phi(source_ctxSort ctx)`;`r:source_calls`;`SUC fuel`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
      `d:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`FST(SND(q:source_nest_kind#(kexpr#source_nest_state)))`;
      `SND(SND(q:source_nest_kind#(kexpr#source_nest_state)))`]SOURCE_NESTED_ORDINARY_CONCLUSION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PAIR];REWRITE_TAC[]];ALL_TAC] THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `d:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`]SOURCE_NEST_POS_CONTAINER_RECURSIVE_CASES) THEN
  ASM_REWRITE_TAC[SOURCE_KIND_ORDINARY_EXACT] THEN DISCH_THEN(X_CHOOSE_THEN `w:kexpr` STRIP_ASSUME_TAC) THENL
   [SUBGOAL_THEN `source_nestedVariableTypes S cval env phi rel d(EForall A B)` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_NESTED_VARIABLE_WHNF THEN MAP_EVERY EXISTS_TAC[`e:kexpr`;`r:source_calls`] THEN ASM_MESON_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `source_constsResolve prior A /\ source_constsResolve prior B` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_RESOLUTION_CALLS;SOURCE_CONSTS_RESOLVE];ALL_TAC] THEN
    SUBGOAL_THEN `source_constsResolve prior(source_inst1(EFVar d A)0 B)` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_RESOLVE_INSTANTIATE THEN ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE];ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `w=EForall A B`]) THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rel:(num->V)->(num->V)->bool`;
      `Level_eval phi(source_ctxSort ctx)`;`env:kenv`;`r:source_calls`;`fuel:num`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
      `d:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`;`A:kexpr`;`B:kexpr`]
      SOURCE_NESTED_PRODUCT_CONCLUSION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC `source_nestedVariableTypes S cval env phi rel d(FST(SND(q:source_nest_kind#(kexpr#source_nest_state))))` THEN
        REWRITE_TAC[SOURCE_NESTED_VARIABLE_TYPES;SOURCE_VARIABLE_TYPE_AT;SOURCE_GRADEDTY] THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[];
        X_GEN_TAC `qr':source_nest_kind#(kexpr#source_nest_state)` THEN DISCH_TAC THEN
        SUBGOAL_THEN `source_nestedRelationFrame S ctx(Level_eval phi(source_ctxSort ctx))prog(SUC d)
          (source_underBoth S cval env phi rel(source_readAt d A))` ASSUME_TAC THENL
         [MATCH_MP_TAC SOURCE_NESTED_RELATION_UNDER THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
        SUBGOAL_THEN `source_nestedVariableTypes S cval env phi(source_underBoth S cval env phi rel(source_readAt d A))
          (SUC d)(source_inst1(EFVar d A)0 B)` ASSUME_TAC THENL
         [MATCH_MP_TAC SOURCE_NESTED_VARIABLE_OPEN_BODY THEN ASM_REWRITE_TAC[];ASM_MESON_TAC[]]];
      REWRITE_TAC[]];
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rel:(num->V)->(num->V)->bool`;
      `Level_eval phi(source_ctxSort ctx)`;`r:source_calls`;`fuel:num`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
      `d:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`;`w:kexpr`;`i:num`;`ty:kexpr`]
      SOURCE_NESTED_HOLE_CONCLUSION) THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `source_nestedVariableTypes S cval env phi rel d w` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_NESTED_VARIABLE_WHNF THEN MAP_EVERY EXISTS_TAC[`e:kexpr`;`r:source_calls`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `source_constsResolve prior w` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_RESOLUTION_CALLS];ALL_TAC] THEN
    SUBGOAL_THEN `source_resolved prior n /\ ALL(source_constsResolve prior)(getAppArgs w)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(SPECL[`w:kexpr`;`prior:kenv`]SOURCE_RESOLVE_HEAD) THEN ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE];
        ASM_MESON_TAC[SOURCE_RESOLVE_ARGS]];ALL_TAC] THEN
    SUBGOAL_THEN `mkAppN(EConst n us)(getAppArgs w)=w` ASSUME_TAC THENL
     [ASM_MESON_TAC[MKAPPN_GETAPP];ALL_TAC] THEN
    SUBGOAL_THEN `ALL(source_frame d)(getAppArgs w)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_NESTED_NONEMPTY_FRAME;SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP];ALL_TAC] THEN
    SUBGOAL_THEN `source_hiAt ctx(LENGTH(prog:source_nest_hole list))+(d-source_hiAt ctx(LENGTH prog))=d` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUB_ADD;ADD_SYM];ALL_TAC] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;
      `blocks:source_lfp_datum list`;`fuel:num`;`prog:source_nest_hole list`;`kb:num`;`d-source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;
      `n:kname`;`us:klevel list`;`getAppArgs w`;`st:source_nest_state`;`res:source_nest_kind#source_nest_state`;
      `rel:(num->V)->(num->V)->bool`;`prior:kenv`]SOURCE_CONTAINER_NESTED_PRIOR_CONTAINER_FIELD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ASM_REWRITE_TAC[] THEN MESON_TAC[]]]);;
let source_container_nested_prior_semantic_step_theorems=["SOURCE_CONTAINER_NESTED_PRIOR_SEMANTIC_STEP",SOURCE_CONTAINER_NESTED_PRIOR_SEMANTIC_STEP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED PRIOR SEMANTIC STEP VERIFIED] %s\n%!" name)source_container_nested_prior_semantic_step_theorems;;
