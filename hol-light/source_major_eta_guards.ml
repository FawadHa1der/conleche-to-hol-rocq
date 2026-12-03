(* Stored generated eta flags retain the exact constructor and former
   metadata consumed by the executable major conversion dispatcher. *)
open Con_leche;;
open Source_resolution_eta_guards;;
open Source_resolution_eta_fold;;
open Source_rec_store;;
open Source_axiom_install;;
let SOURCE_RULE_ETA_CAPS = prove
 (`!env rl cvj cnP cnF tn tus former caps.
   source_ruleEtaGuard env rl /\ rr_eta rl /\
   Env_find env(rr_ctor rl)=SOME(CICtor cvj cnP cnF) /\
   getAppFn(source_piResult(cv_type cvj))=EConst tn tus /\
   Env_find env tn=SOME(CIIndAll former caps) ==>
   caps_eta caps /\ caps_etaCtor caps=rr_ctor rl /\ cv_lparams cvj=cv_lparams former`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_recRuleEtaOf(Env_find env)(rr_ctor rl)` MP_TAC THENL
   [ASM_MESON_TAC[SOURCE_RULE_ETA_GUARD];ASM_REWRITE_TAC[SOURCE_REC_RULE_ETA_OF]]);;
let SOURCE_STORED_REC_ETA_GUARDS = prove
 (`!env n cv mi rp rules. source_storedEtaGuards env env /\
   Env_find env n=SOME(CIRec cv mi rp rules) ==> ALL(source_ruleEtaGuard env)rules`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP
    (SPEC `CIRec cv mi rp rules`(REWRITE_RULE[SOURCE_STORED_ETA_GUARDS;GSYM ALL_MEM]
      (ASSUME `source_storedEtaGuards env env`)))
    (MATCH_MP SOURCE_ENV_FIND_MEMBER(ASSUME `Env_find env n=SOME(CIRec cv mi rp rules)`))) THEN
  REWRITE_TAC[SOURCE_INFO_REC_ETA]);;
let SOURCE_ACCEPTED_REC_ETA_GUARDS = prove
 (`!ds r pins fe n cv mi rp rules. source_checkFullFold r pins source_fullEmpty ds=INR fe /\
   Env_find(source_flattenEnv fe)n=SOME(CIRec cv mi rp rules) ==>
   ALL(source_ruleEtaGuard(source_flattenEnv fe))rules`,
  MESON_TAC[SOURCE_ACCEPTED_FOLD_STORED_ETA;SOURCE_STORED_REC_ETA_GUARDS]);;
let source_major_eta_guards_theorems=[
 "SOURCE_RULE_ETA_CAPS",SOURCE_RULE_ETA_CAPS;
 "SOURCE_STORED_REC_ETA_GUARDS",SOURCE_STORED_REC_ETA_GUARDS;
 "SOURCE_ACCEPTED_REC_ETA_GUARDS",SOURCE_ACCEPTED_REC_ETA_GUARDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE MAJOR ETA GUARDS VERIFIED] %s\n%!" name)source_major_eta_guards_theorems;;
