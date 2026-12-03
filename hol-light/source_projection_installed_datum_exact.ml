(* The current block's recorded datum belongs to the installed state even
   when its formers have zero parameters.  Table proofs select this datum
   directly instead of asking the positive-container lookup service. *)
open Con_leche;;
open Source_context_exact;;
open Source_container_history_installed_state;;
open Source_container_lfp_state;;
open Source_container_static_state;;
open Source_stored_lfp_state;;
open Source_stored_lfp_domain_state;;
open Source_stored_lfp_names;;
open Source_stored_lfp_shape;;
open Source_stored_injection_law;;
open Source_stored_ctor_syntax_state;;
open Source_stored_ctor_parameters;;
let SOURCE_INSTALLED_PROJECTION_DATUM_EXACT = prove
 (`!S env cval blocks D.
   source_containerHistoryInstalledState S env cval blocks /\ MEM D blocks ==>
   source_lfpFormerRecord S D env cval /\ source_lfpInjectionLaw S D /\
   source_lfpConstructorDomains S D env /\ source_lfpTableShape D /\
   source_lfpCtorSyntax D env /\ source_lfpCtorParameters S D cval env /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (source_context_tactic(fun local -> MP_TAC(REWRITE_RULE[
    SOURCE_CONTAINER_HISTORY_INSTALLED_STATE;SOURCE_LFP_CONTAINER_SUPPORTED_STATE;
    SOURCE_LFP_CONTAINER_READING_STATE;SOURCE_LFP_CONTAINER_FORMER_STATE;
    SOURCE_LFP_CONTAINER_STATIC_STATE]
    (local `source_containerHistoryInstalledState S env cval blocks`)))) THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
  [   (source_context_tactic(fun local -> ACCEPT_TAC(MATCH_MP
     (SPEC `D:source_lfp_datum`(REWRITE_RULE[SOURCE_LFP_FORMER_RECORDS]
       (local `source_lfpFormerRecords S env cval blocks`)))
     (local `MEM(D:source_lfp_datum)blocks`))));
   (source_context_tactic(fun local -> ACCEPT_TAC(MATCH_MP
     (SPEC `D:source_lfp_datum`(REWRITE_RULE[SOURCE_LFP_INJECTION_COVERAGE]
       (local `source_lfpInjectionCoverage S blocks`)))
     (local `MEM(D:source_lfp_datum)blocks`))));
   (source_context_tactic(fun local -> ACCEPT_TAC(MATCH_MP
     (SPEC `D:source_lfp_datum`(REWRITE_RULE[SOURCE_LFP_CONSTRUCTOR_COVERAGE]
       (local `source_lfpConstructorCoverage S env blocks`)))
     (local `MEM(D:source_lfp_datum)blocks`))));
   (source_context_tactic(fun local -> ACCEPT_TAC(MATCH_MP
     (SPEC `D:source_lfp_datum`(REWRITE_RULE[SOURCE_LFP_SHAPE_COVERAGE]
       (local `source_lfpShapeCoverage blocks`)))
     (local `MEM(D:source_lfp_datum)blocks`))));
   (source_context_tactic(fun local -> ACCEPT_TAC(MATCH_MP
     (SPEC `D:source_lfp_datum`(REWRITE_RULE[SOURCE_LFP_CTOR_SYNTAX_COVERAGE]
       (local `source_lfpCtorSyntaxCoverage env blocks`)))
     (local `MEM(D:source_lfp_datum)blocks`))));
   (source_context_tactic(fun local -> ACCEPT_TAC(MATCH_MP
     (SPEC `D:source_lfp_datum`(REWRITE_RULE[SOURCE_LFP_CTOR_PARAMETER_COVERAGE]
       (local `source_lfpCtorParameterCoverage S cval env blocks`)))
     (local `MEM(D:source_lfp_datum)blocks`))));
   (source_context_tactic(fun local -> ACCEPT_TAC(MATCH_MP
     (SPEC `D:source_lfp_datum`(REWRITE_RULE[SOURCE_LFP_NAME_COVERAGE]
       (local `source_lfpNameCoverage env cval blocks`)))
     (local `MEM(D:source_lfp_datum)blocks`))))]);;
let source_projection_installed_datum_exact_theorems=[
 "SOURCE_INSTALLED_PROJECTION_DATUM_EXACT",SOURCE_INSTALLED_PROJECTION_DATUM_EXACT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INSTALLED PROJECTION DATUM EXACT VERIFIED] %s\n%!" name)source_projection_installed_datum_exact_theorems;;
