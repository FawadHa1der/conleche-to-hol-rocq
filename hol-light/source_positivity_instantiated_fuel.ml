(* Fuel induction retains the same forest with exact constructor-table
   coverage. No record-preservation or callback assumption remains. *)
open Con_leche;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_cache;;
open Source_positivity_instantiated_leaf;;
open Source_positivity_instantiated_hole;;
open Source_positivity_instantiated_container_run;;
open Source_positivity_recorded_state;;
open Source_positivity_run_cases;;
let SOURCE_POS_INST_FUEL_RUN = prove
 (`!fuel r env ctx prog dep kb e st q.
   source_posInstRecordedCache r env ctx st /\
   source_nestPos r env ctx fuel prog dep kb e st=INR q ==>
   source_posInstRecordedCache r env ctx (SND(SND q)) /\
   ?ts. source_posInstDeriv r env ctx(SourcePosField prog dep kb e(FST q)(FST(SND q)))ts /\
    source_posNodesIn r env ctx st(SND(SND q))ts`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_NEST_POS;SOURCE_FAIL;distinctness "sum"];ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "fuel_induction") THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?w. source_call_whnf r env dep e=INR w` (X_CHOOSE_TAC `w:kexpr`) THENL
   [ASM_MESON_TAC[SOURCE_NEST_POS_WHNF];ALL_TAC] THEN
  ASM_CASES_TAC `source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))w` THENL
   [ALL_TAC;
    MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
     `dep:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`;`w:kexpr`]
     SOURCE_POS_INST_ORDINARY_RUN) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_POS_NODES_IN_NIL]] THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
   `dep:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`;`w:kexpr`]
   SOURCE_POS_OCCURRING_RUN_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `A:kexpr`(X_CHOOSE_THEN `B:kexpr`(X_CHOOSE_THEN `qr:source_nest_kind#(kexpr#source_nest_state)` STRIP_ASSUME_TAC)))
   (DISJ_CASES_THEN2(X_CHOOSE_THEN `i:num`(X_CHOOSE_THEN `ty:kexpr` ASSUME_TAC))
    (X_CHOOSE_THEN `n:kname`(X_CHOOSE_THEN `us:klevel list`(X_CHOOSE_THEN `res:source_nest_kind#source_nest_state` STRIP_ASSUME_TAC))))) THENL
   [REMOVE_THEN "fuel_induction"(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
     `prog:source_nest_hole list`;`SUC dep`;`SUC kb`;`source_inst1(EFVar dep A)0 B`;`st:source_nest_state`;
     `qr:source_nest_kind#(kexpr#source_nest_state)`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `ts:source_pos_tree list` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[FST;SND] THEN EXISTS_TAC `ts:source_pos_tree list` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(List.nth(CONJUNCTS SOURCE_POS_INST_DERIV_RULES)1) THEN EXISTS_TAC `B:kexpr` THEN ASM_MESON_TAC[];
    MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
     `dep:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`;
     `w:kexpr`;`i:num`;`ty:kexpr`]SOURCE_POS_INST_HOLE_RUN) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_POS_NODES_IN_NIL];
    MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`source_nestPos r env ctx fuel`;
     `prog:source_nest_hole list`;`dep:num`;`kb:num`;`e:kexpr`;`w:kexpr`;`n:kname`;`us:klevel list`;
     `st:source_nest_state`;`res:source_nest_kind#source_nest_state`]SOURCE_POS_INST_CONTAINER_RUN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ASM_REWRITE_TAC[FST;SND]]]);;
let source_positivity_instantiated_fuel_theorems=["SOURCE_POS_INST_FUEL_RUN",SOURCE_POS_INST_FUEL_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY INSTANTIATED FUEL VERIFIED] %s\n%!" name)source_positivity_instantiated_fuel_theorems;;
