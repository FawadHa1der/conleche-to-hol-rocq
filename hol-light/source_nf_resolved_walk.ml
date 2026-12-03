(* Fuel induction discharges every recursive preservation premise in the
   actual positivity traversal; unsupported source inputs are not inferred
   from semantic equality or from the existence of a typing valuation. *)
open Con_leche;;
open Source_inference;;
open Source_nf_resolved_cont;;
open Source_nf_resolved_record;;
open Source_normal_walk_cases;;
open Source_resolution_syntax;;
open Source_declaration_checks;;
open Source_nest_walk;;
let SOURCE_NEST_POS_NFS_RESOLVED = prove
 (`!fuel r env ctx prog dep kb e st q.
   source_resolutionCalls env env r /\ source_storedResolved env env /\ source_ctxFind ctx=Env_find env /\
   ALL(source_resolved env)(source_ctxNames ctx) /\ ALL(source_constsResolve env)(source_ctxParams ctx) /\
   source_stackResolved env prog /\ source_constsResolve env e /\ source_nfAll(source_nfResolved env)st /\
   source_nestPos r env ctx fuel prog dep kb e st=INR q ==>
   source_nfAll(source_nfResolved env)(SND(SND q))`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_NEST_POS;SOURCE_FAIL;distinctness "sum"];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "fuel_induction") THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `dep:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`]SOURCE_NEST_POS_STATE_CASES) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN `source_constsResolve env(w:kexpr)` ASSUME_TAC THENL
   [MP_TAC(CONJUNCT1(CONJUNCT2(REWRITE_RULE[SOURCE_RESOLUTION_CALLS](ASSUME `source_resolutionCalls env env r`)))) THEN
    DISCH_THEN(MP_TAC o SPECL[`dep:num`;`e:kexpr`;`w:kexpr`]) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  STRIP_TAC THENL
   [ASM_REWRITE_TAC[];
    SUBGOAL_THEN `source_constsResolve env A /\ source_constsResolve env B` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `source_constsResolve env(w:kexpr)` THEN ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE];ALL_TAC] THEN
    SUBGOAL_THEN `source_constsResolve env(source_inst1(EFVar dep A)0 B)` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_RESOLVE_INSTANTIATE THEN ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE];ALL_TAC] THEN
    USE_THEN "fuel_induction"(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
      `prog:source_nest_hole list`;`SUC dep`;`SUC kb`;`source_inst1(EFVar dep A)0 B`;`st:source_nest_state`;
      `qr:source_nest_kind#(kexpr#source_nest_state)`]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `source_nfAll(source_nfResolved env)(SND(res:source_nest_kind#source_nest_state))` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_NEST_CONT_NFS_RESOLVED THEN
      MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`r:source_calls`;`fuel:num`;`prog:source_nest_hole list`;`kb:num`;`n:kname`;`us:klevel list`;
       `getAppArgs w`;`st:source_nest_state`] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [MATCH_MP_TAC SOURCE_RESOLVE_ARGS THEN FIRST_ASSUM ACCEPT_TAC;
        MAP_EVERY X_GEN_TAC[`prog':source_nest_hole list`;`dep':num`;`e':kexpr`;`before:source_nest_state`;
         `q':source_nest_kind#(kexpr#source_nest_state)`] THEN STRIP_TAC THEN
        USE_THEN "fuel_induction"(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
         `prog':source_nest_hole list`;`dep':num`;`0`;`e':kexpr`;`before:source_nest_state`;
         `q':source_nest_kind#(kexpr#source_nest_state)`]) THEN
        ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]];
      ASM_REWRITE_TAC[]]]);;
let source_nf_resolved_walk_theorems=["SOURCE_NEST_POS_NFS_RESOLVED",SOURCE_NEST_POS_NFS_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NF RESOLVED WALK VERIFIED] %s\n%!" name)source_nf_resolved_walk_theorems;;
