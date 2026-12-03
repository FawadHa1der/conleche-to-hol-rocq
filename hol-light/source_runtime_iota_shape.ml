(* Concrete metadata guards apply both to completed declarations and to
   internal construction stores. They state syntax/lookup properties only. *)
open Con_leche;;
open Source_declaration_iota_scope;;
open Source_k_capability_fold;;
open Source_sort_capability_fold;;
open Source_resolution_eta_fold;;
open Source_major_eta_guards;;
open Source_prepare_construction_sound;;
let SOURCE_RUNTIME_IOTA_SHAPE = new_definition
 `source_runtimeIotaShape env <=> source_rulesScoped env /\ source_ruleRhsScoped env /\
   source_kShapeState env /\ source_sortGuardState env /\ source_storedEtaGuards env env`;;
let SOURCE_ACCEPTED_RUNTIME_IOTA_SHAPE = prove
 (`!ds r pins fe. source_checkFullFold r pins source_fullEmpty ds=INR fe ==>
   source_runtimeIotaShape(source_flattenEnv fe)`,
  REWRITE_TAC[SOURCE_RUNTIME_IOTA_SHAPE] THEN
  MESON_TAC[SOURCE_ACCEPTED_FOLD_IOTA_SCOPE;SOURCE_K_ACCEPTED_FOLD_CAPABILITY;
    SOURCE_SORT_ACCEPTED_FOLD_CAPABILITY;SOURCE_ACCEPTED_FOLD_STORED_ETA]);;
let SOURCE_STATE_PREPARE_CONSTRUCTION = prove
 (`!S cval env phi coreMode mode limit fuel recName cv mi rp rules d major out.
   SetTheory S /\ GradedEnvModel S env cval /\ source_verifiedChecks mode /\
   source_etaBuildValues S cval env /\ source_runtimeIotaShape env /\
   Env_find env recName=SOME(CIRec cv mi rp rules) /\
   (!n. n<=limit ==> source_callsSound S cval env phi(source_pureKnot coreMode n)) /\ fuel<=limit /\
   source_prepareMajor mode(source_pureKnot coreMode fuel)env d recName rules major=INR out ==>
   source_redClaim S cval env phi d major out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_ruleEtaGuard env)rules` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_STORED_REC_ETA_GUARDS THEN
    MAP_EVERY EXISTS_TAC[`recName:kname`;`cv:constant_val`;`mi:num`;`rp:num`] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_RUNTIME_IOTA_SHAPE];FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_PREPARE_CONSTRUCTION_SOUND)))SOURCE_PREPARE_CONSTRUCTION_SOUND) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;
let source_runtime_iota_shape_theorems=[
 "SOURCE_ACCEPTED_RUNTIME_IOTA_SHAPE",SOURCE_ACCEPTED_RUNTIME_IOTA_SHAPE;
 "SOURCE_STATE_PREPARE_CONSTRUCTION",SOURCE_STATE_PREPARE_CONSTRUCTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RUNTIME IOTA SHAPE VERIFIED] %s\n%!" name)source_runtime_iota_shape_theorems;;
