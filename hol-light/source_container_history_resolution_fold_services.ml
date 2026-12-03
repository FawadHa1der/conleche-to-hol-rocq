(* The preceding accepted environment may contain earlier generated recursors.
   Its actual historical checker services are used throughout this proof. *)
(* Accepted folds discharge raw stored syntax, projection bodies and eta
   heads before temporary former normalization; native certificates remain
   those constructed by the current checker state. *)
open Con_leche;;
open Source_container_history_services;;
open Source_container_history_nonrecursive_prior_fields;;
open Source_resolution_declaration_store;;
open Source_resolution_formers;;
open Source_resolution_knot;;
open Source_resolution_native;;
open Source_resolution_table_fold;;
open Source_container_history_state;;
open Source_container_history_state;;
open Source_container_ctor_history_install;;
open Source_resolution_eta_fold;;
let SOURCE_CONTAINER_HISTORY_ACCEPTED_FOLD_RESOLUTION_METADATA = prove
 (`!ds r pins out. source_checkFullFold r pins source_fullEmpty ds=INR out ==>
   source_storedResolved(source_flattenEnv out)(source_flattenEnv out) /\
   source_resolutionProjections(source_flattenEnv out)(source_flattenEnv out) /\
   source_resolutionInstalledHeads(source_flattenEnv out)(source_flattenEnv out)`,
  MESON_TAC[SOURCE_ACCEPTED_FOLD_STORED_RESOLVED;SOURCE_ACCEPTED_FOLD_PROJECTION_RESOLVED;SOURCE_ACCEPTED_FOLD_INSTALLED_HEADS]);;
let SOURCE_CONTAINER_HISTORY_ACCEPTED_FOLD_RESOLUTION_KNOT = prove
 (`!ds r pins out S cval mode fuel. source_checkFullFold r pins source_fullEmpty ds=INR out /\
   source_natCertified S cval(source_flattenEnv out) /\ source_wfCertified S cval(source_flattenEnv out) ==>
   source_resolutionCalls(source_flattenEnv out)(source_flattenEnv out)(source_pureKnot mode fuel)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_RESOLUTION_KNOT THEN REWRITE_TAC[SOURCE_RESOLUTION_STORED] THEN
  ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_FOLD_RESOLUTION_METADATA;SOURCE_ACCEPTED_FOLD_RESOLUTION_SERVICES;SOURCE_NATIVE_CERTIFIED_RESOLUTION]);;
let SOURCE_CONTAINER_HISTORY_ACCEPTED_FORMER_RESOLUTION_KNOT = prove
 (`!ds r pins base S cval cr p isRec out cvs p1 mode fuel. source_checkFullFold r pins source_fullEmpty ds=INR base /\
   source_natCertified S cval(source_flattenEnv base) /\ source_wfCertified S cval(source_flattenEnv base) /\
   source_checkBlockInds cr(source_flattenEnv base)p isRec=INR(out,cvs,p1) ==>
   source_resolutionCalls(source_flattenEnv base)out(source_pureKnot mode fuel)`,
  MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_FOLD_RESOLUTION_METADATA;SOURCE_ACCEPTED_FORMERS_RESOLVING_KNOT]);;
let SOURCE_CONTAINER_HISTORY_NONRECURSIVE_PRIOR_FIELDS_FOLD = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode outs st iws first phi rho values.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   (!cs c. MEM cs css /\ MEM c cs ==> ALL(source_literalsResolved(source_flattenEnv base))(FST(source_piBinders(cv_type(FST c))))) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_nthOption cvs 0=SOME first /\
   source_spineFit S cval(source_flattenEnv base)phi rho(source_formerParameters(source_bs_nP p)first)values ==>
   ALL2(ALL2(source_priorCtorFields S cval(source_flattenEnv base)
     (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out phi
     (source_recordedCarrierFrame S cval(source_flattenEnv base)phi ctx rho values iws p1 outs)(source_hiAt ctx 0)))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC(SPEC_ALL SOURCE_CONTAINER_HISTORY_NONRECURSIVE_PRIOR_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_FOLD_RESOLUTION_METADATA]);;
let source_container_history_resolution_fold_services_theorems=[
 "SOURCE_CONTAINER_HISTORY_ACCEPTED_FOLD_RESOLUTION_METADATA",SOURCE_CONTAINER_HISTORY_ACCEPTED_FOLD_RESOLUTION_METADATA;
 "SOURCE_CONTAINER_HISTORY_ACCEPTED_FOLD_RESOLUTION_KNOT",SOURCE_CONTAINER_HISTORY_ACCEPTED_FOLD_RESOLUTION_KNOT;
 "SOURCE_CONTAINER_HISTORY_ACCEPTED_FORMER_RESOLUTION_KNOT",SOURCE_CONTAINER_HISTORY_ACCEPTED_FORMER_RESOLUTION_KNOT;
 "SOURCE_CONTAINER_HISTORY_NONRECURSIVE_PRIOR_FIELDS_FOLD",SOURCE_CONTAINER_HISTORY_NONRECURSIVE_PRIOR_FIELDS_FOLD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RESOLUTION FOLD SERVICES VERIFIED] %s\n%!" name)source_container_history_resolution_fold_services_theorems;;
