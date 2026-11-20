(* The actual fueled positivity walk preserves execution provenance.
   Its recursive callback premises are discharged by fuel induction. *)
open Con_leche;;
open Source_nf_container_execution;;
open Source_normal_walk_cases;;
let SOURCE_NEST_POS_EXECUTED = prove
 (`!fuel r env ctx prog dep kb e st q.
   source_nfsExecuted r env ctx st /\ source_nestPos r env ctx fuel prog dep kb e st=INR q ==>
   source_nfsExecuted r env ctx(SND(SND q))`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_NEST_POS;SOURCE_FAIL;distinctness "sum"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `dep:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`]SOURCE_NEST_POS_STATE_CASES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `w:kexpr` STRIP_ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
      `prog:source_nest_hole list`;`SUC dep`;`SUC kb`;`source_inst1(EFVar dep A)0 B`;`st:source_nest_state`;
      `qr:source_nest_kind#(kexpr#source_nest_state)`]) THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `source_nfsExecuted r env ctx(SND(res:source_nest_kind#source_nest_state))` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_NEST_CONT_EXECUTED THEN
      MAP_EVERY EXISTS_TAC[`fuel:num`;
       `prog:source_nest_hole list`;`kb:num`;`n:kname`;`us:klevel list`;`getAppArgs w`;`st:source_nest_state`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
       `prog':source_nest_hole list`;`dep':num`;`0`;`e':kexpr`;`before:source_nest_state`;
       `q':source_nest_kind#(kexpr#source_nest_state)`]) THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]]);;
let source_nf_walk_execution_theorems=["SOURCE_NEST_POS_EXECUTED",SOURCE_NEST_POS_EXECUTED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NF WALK EXECUTION VERIFIED] %s\n%!" name)source_nf_walk_execution_theorems;;
