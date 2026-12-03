(* Service induction classifies the actual stored entry into primitive
   semantics or a concrete accepted graph-construction record. *)
open Con_leche;;
open Source_generated_history_iota;;
open Source_generated_recursor_history;;
open Source_primitive_iota_entry;;
open Source_iota_facts;;
open Source_major;;
open Source_structure_services;;
let SOURCE_RECURSOR_HISTORY_STATE = new_definition
 `source_recursorHistoryState S cval env <=> !c cv mi rp rules.
   Env_find env c=SOME(CIRec cv mi rp rules) ==>
   rules=[] \/ (c=natRecName /\ NatInterpretation S env cval) \/
   (c=eqRecName /\ EqInterpretation S env cval) \/
   (c=quotLiftName /\ QuotInterpretation S env cval /\ Env_find env eqName=SOME eqCI) \/
   (c=quotIndName /\ QuotInterpretation S env cval) \/
   source_generatedRecursorHistory S cval env c`;;
let SOURCE_RECURSOR_HISTORY_IOTA = prove
 (`!S cval env phi mode fuel d e result.
   SetTheory S /\ GradedEnvModel S env cval /\ source_verifiedChecks mode /\
   source_etaBuildValues S cval env /\
   source_runtimeIotaShape env /\
   source_recursorHistoryState S cval env /\
   (!n. n<=fuel ==> source_callsSound S cval env phi(source_pureKnot mode n)) /\
   source_runIota mode(source_pureKnot mode fuel)env d e=INR(SOME result) ==>
   source_redClaim S cval env phi d e result`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_runIota mode(source_pureKnot mode fuel)env d e=INR(SOME result)`) THEN
  REWRITE_TAC[SOURCE_RUN_IOTA;SOURCE_IOTA_REC_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:kname`(X_CHOOSE_THEN `us:klevel list`(X_CHOOSE_THEN `cv:constant_val`
   (X_CHOOSE_THEN `mi:num`(X_CHOOSE_THEN `rp:num`(X_CHOOSE_THEN `rules:rec_rule list`
    (X_CHOOSE_THEN `prepared:kexpr` STRIP_ASSUME_TAC))))))) THEN
  MP_TAC(SPECL[`c:kname`;`cv:constant_val`;`mi:num`;`rp:num`;`rules:rec_rule list`]
    (REWRITE_RULE[SOURCE_RECURSOR_HISTORY_STATE](ASSUME `source_recursorHistoryState S cval env`))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (DISJ_CASES_THEN2 ASSUME_TAC(DISJ_CASES_THEN2 ASSUME_TAC
    (DISJ_CASES_THEN2 ASSUME_TAC(DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC))))) THENL
   [ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;
    MP_TAC(SPECL(List.map(vsubst[
      `cval:kname->(kname->num)->V`,`runtimeVal:kname->(kname->num)->V`;`env:kenv`,`runtimeEnv:kenv`;
      `mode:source_mode`,`runtimeMode:source_mode`;`c:kname`,`name:kname`])
      (fst(strip_forall(concl SOURCE_GENERATED_HISTORY_IOTA))))SOURCE_GENERATED_HISTORY_IOTA) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]] THEN
  MATCH_MP_TAC SOURCE_PRIMITIVE_IOTA_ENTRY THEN
  MAP_EVERY EXISTS_TAC[`mode:source_mode`;`fuel:num`;`c:kname`;`cv:constant_val`;
    `mi:num`;`rp:num`;`rules:rec_rule list`;`us:klevel list`] THEN
  ASM_REWRITE_TAC[]);;
let source_recursor_history_services_theorems=["SOURCE_RECURSOR_HISTORY_IOTA",SOURCE_RECURSOR_HISTORY_IOTA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSOR HISTORY SERVICES VERIFIED] %s\n%!" name)source_recursor_history_services_theorems;;
