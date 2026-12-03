(* Old recursor histories and primitive records survive any exact retained
   extension with a proved graded transfer. *)
open Con_leche;;
open Source_primitive_interpretation_retained;;
open Source_generated_recursor_history;;
open Source_recursor_history_services;;
open Source_resolution_reading;;
open Source_declaration_checks;;
let SOURCE_RECURSOR_HISTORY_RETAINED_ENTRY = prove
 (`!S env cval out next c cv mi rp rules.
   source_recursorHistoryState S cval env /\ Env_find env c=SOME(CIRec cv mi rp rules) /\
   GradedTransfer S cval env next out /\ source_retainedNames cval env next out ==>
   rules=[] \/ (c=natRecName /\ NatInterpretation S out next) \/
   (c=eqRecName /\ EqInterpretation S out next) \/
   (c=quotLiftName /\ QuotInterpretation S out next /\ Env_find out eqName=SOME eqCI) \/
   (c=quotIndName /\ QuotInterpretation S out next) \/
   source_generatedRecursorHistory S next out c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`c:kname`;`cv:constant_val`;`mi:num`;`rp:num`;`rules:rec_rule list`]
    (REWRITE_RULE[SOURCE_RECURSOR_HISTORY_STATE](ASSUME `source_recursorHistoryState S cval env`))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (DISJ_CASES_THEN2 STRIP_ASSUME_TAC(DISJ_CASES_THEN2 STRIP_ASSUME_TAC
    (DISJ_CASES_THEN2 STRIP_ASSUME_TAC(DISJ_CASES_THEN2 STRIP_ASSUME_TAC ASSUME_TAC))))) THENL
   [ASM_REWRITE_TAC[];
    ASM_MESON_TAC[SOURCE_NAT_INTERPRETATION_RETAINED];
    ASM_MESON_TAC[SOURCE_EQ_INTERPRETATION_RETAINED];
    SUBGOAL_THEN `Env_find out eqName=SOME eqCI` ASSUME_TAC THENL
     [MP_TAC(SPEC `eqName`(REWRITE_RULE[SOURCE_RETAINED_NAMES]
       (ASSUME `source_retainedNames cval env next out`))) THEN
      ASM_REWRITE_TAC[SOURCE_RESOLVED;distinctness "option"] THEN MESON_TAC[];
      ASM_MESON_TAC[SOURCE_QUOT_INTERPRETATION_RETAINED]];
    ASM_MESON_TAC[SOURCE_QUOT_INTERPRETATION_RETAINED];
    REPEAT DISJ2_TAC THEN MATCH_MP_TAC SOURCE_GENERATED_RECURSOR_HISTORY_TRANSFER THEN
    MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN ASM_REWRITE_TAC[]]);;
let source_history_retained_entry_theorems=["SOURCE_RECURSOR_HISTORY_RETAINED_ENTRY",SOURCE_RECURSOR_HISTORY_RETAINED_ENTRY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE HISTORY RETAINED ENTRY VERIFIED] %s\n%!" name)source_history_retained_entry_theorems;;
