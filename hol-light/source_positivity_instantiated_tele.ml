(* Sequential actual fields preserve the recorded nodes in the same forest,
   transporting earlier node records through later constructor-table appends. *)
open Con_leche;;
open Source_positivity_instantiated_derivation;;
open Source_nested_telescope_walk;;
open Source_positivity_recorded_state;;
let SOURCE_POS_INST_TELE_RUN = prove
 (`!n r env ctx P rec prog base j cur st ks nds body st'.
   P st /\
   (!d e before q. P before /\ rec prog d 0 e before=INR q ==>
     P(SND(SND q)) /\ ?ts. source_posInstDeriv r env ctx(SourcePosField prog d 0 e(FST q)(FST(SND q)))ts /\
       source_posNodesIn r env ctx before(SND(SND q))ts) /\
   source_nestFields rec prog base n j cur st=INR(ks,(nds,(body,st'))) ==>
   P st' /\ ?ts. source_posInstDeriv r env ctx(SourcePosTele prog base n j cur ks nds body)ts /\ source_posNodesIn r env ctx st st' ts`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_FIELDS;injectivity "sum";PAIR_EQ] THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `[]:source_pos_tree list` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[List.nth(CONJUNCTS SOURCE_POS_INST_DERIV_RULES)8];
     MATCH_MP_TAC SOURCE_POS_NODES_IN_NIL THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "tail_induction") THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`n:num`;`rec:source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
   `prog:source_nest_hole list`;`base:num`;`j:num`;`cur:kexpr`;`st:source_nest_state`;
   `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`]SOURCE_NEST_FIELDS_STEP_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `A:kexpr`(X_CHOOSE_THEN `B:kexpr`
   (X_CHOOSE_THEN `q:source_nest_kind#(kexpr#source_nest_state)`(X_CHOOSE_THEN `ks':source_nest_kind list`
    (X_CHOOSE_THEN `nds':kexpr list` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `P(SND(SND(q:source_nest_kind#(kexpr#source_nest_state)))) /\
    ?ts. source_posInstDeriv r env ctx(SourcePosField prog(base+j)0 A(FST q)(FST(SND q)))ts /\
      source_posNodesIn r env ctx st(SND(SND q))ts`
    (CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `ts:source_pos_tree list` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  REMOVE_THEN "tail_induction"(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
   `P:source_nest_state->bool`;
   `rec:source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
   `prog:source_nest_hole list`;`base:num`;`SUC j`;`source_inst1(EFVar(base+j)A)0 B`;
   `SND(SND(q:source_nest_kind#(kexpr#source_nest_state)))`;`ks':source_nest_kind list`;`nds':kexpr list`;
   `body:kexpr`;`st':source_nest_state`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `ts':source_pos_tree list` STRIP_ASSUME_TAC))] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `APPEND(ts:source_pos_tree list)ts'` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(List.nth(CONJUNCTS SOURCE_POS_INST_DERIV_RULES)9) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_POS_NODES_IN_TRANS THEN EXISTS_TAC `SND(SND(q:source_nest_kind#(kexpr#source_nest_state)))` THEN ASM_REWRITE_TAC[]]);;
let source_positivity_instantiated_tele_theorems=["SOURCE_POS_INST_TELE_RUN",SOURCE_POS_INST_TELE_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY INSTANTIATED TELE VERIFIED] %s\n%!" name)source_positivity_instantiated_tele_theorems;;
