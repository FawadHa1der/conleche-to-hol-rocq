(* The executed sequential telescope loop builds the forest by concatenating
   each real callback's forest, preserving the cache predicate between calls. *)
open Con_leche;;
open Source_positivity_derivation;;
open Source_nested_telescope_walk;;
let SOURCE_POS_TELE_RUN_DERIVATION = prove
 (`!n r env ctx P rec prog base j cur st ks nds body st'.
   P st /\
   (!d e before q. P before /\ rec prog d 0 e before=INR q ==>
     P(SND(SND q)) /\ ?ts. source_posDeriv r env ctx(SourcePosField prog d 0 e(FST q)(FST(SND q)))ts) /\
   source_nestFields rec prog base n j cur st=INR(ks,(nds,(body,st'))) ==>
   P st' /\ ?ts. source_posDeriv r env ctx(SourcePosTele prog base n j cur ks nds body)ts`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_FIELDS;injectivity "sum";PAIR_EQ] THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `[]:source_pos_tree list` THEN
    ASM_MESON_TAC[List.nth(CONJUNCTS SOURCE_POS_DERIV_RULES)8];ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "tail_induction") THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`n:num`;`rec:source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
   `prog:source_nest_hole list`;`base:num`;`j:num`;`cur:kexpr`;`st:source_nest_state`;
   `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`]SOURCE_NEST_FIELDS_STEP_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `A:kexpr`(X_CHOOSE_THEN `B:kexpr`
   (X_CHOOSE_THEN `q:source_nest_kind#(kexpr#source_nest_state)`(X_CHOOSE_THEN `ks':source_nest_kind list`
    (X_CHOOSE_THEN `nds':kexpr list` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `P(SND(SND(q:source_nest_kind#(kexpr#source_nest_state)))) /\
    ?ts. source_posDeriv r env ctx(SourcePosField prog(base+j)0 A(FST q)(FST(SND q)))ts`
    (CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_TAC `ts:source_pos_tree list`)) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  USE_THEN "tail_induction"(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
   `P:source_nest_state->bool`;
   `rec:source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
   `prog:source_nest_hole list`;`base:num`;`SUC j`;`source_inst1(EFVar(base+j)A)0 B`;
   `SND(SND(q:source_nest_kind#(kexpr#source_nest_state)))`;`ks':source_nest_kind list`;`nds':kexpr list`;
   `body:kexpr`;`st':source_nest_state`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_TAC `ts':source_pos_tree list`))] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `APPEND(ts:source_pos_tree list)ts'` THEN
  MATCH_MP_TAC(List.nth(CONJUNCTS SOURCE_POS_DERIV_RULES)9) THEN ASM_REWRITE_TAC[]);;
let source_positivity_tele_derivation_theorems=["SOURCE_POS_TELE_RUN_DERIVATION",SOURCE_POS_TELE_RUN_DERIVATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY TELE DERIVATION VERIFIED] %s\n%!" name)source_positivity_tele_derivation_theorems;;
