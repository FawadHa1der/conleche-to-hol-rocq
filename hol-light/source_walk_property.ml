(* The actual fueled positivity walk preserves execution provenance.
   Its recursive callback premises are discharged by fuel induction. *)
open Con_leche;;
open Source_container_property;;
open Source_normal_walk_cases;;
let SOURCE_NEST_POS_PROPERTY = prove
 (`!fuel P r env ctx prog dep kb e st q.
   source_nestedRecordRule P ctx r env /\ source_nfAll P st /\ source_nestPos r env ctx fuel prog dep kb e st=INR q ==>
   source_nfAll P(SND(SND q))`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_NEST_POS;SOURCE_FAIL;distinctness "sum"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `dep:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`]SOURCE_NEST_POS_STATE_CASES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `w:kexpr` STRIP_ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL[`P:source_nest_ctor_nf->bool`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
      `prog:source_nest_hole list`;`SUC dep`;`SUC kb`;`source_inst1(EFVar dep A)0 B`;`st:source_nest_state`;
      `qr:source_nest_kind#(kexpr#source_nest_state)`]) THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `source_nfAll P(SND(res:source_nest_kind#source_nest_state))` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_NEST_CONT_PROPERTY THEN
      MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:num`;
       `prog:source_nest_hole list`;`kb:num`;`n:kname`;`us:klevel list`;`getAppArgs w`;`st:source_nest_state`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL[`P:source_nest_ctor_nf->bool`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
       `prog':source_nest_hole list`;`dep':num`;`0`;`e':kexpr`;`before:source_nest_state`;
       `q':source_nest_kind#(kexpr#source_nest_state)`]) THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]]);;
let source_walk_property_theorems=["SOURCE_NEST_POS_PROPERTY",SOURCE_NEST_POS_PROPERTY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE WALK PROPERTY VERIFIED] %s\n%!" name)source_walk_property_theorems;;
