(* The initial source checker discharges every semantic service concretely. *)
open Con_leche;;
open Source_inference;;
open Source_iota;;
open Source_major;;
open Source_whnf_core;;
open Source_certificates;;
open Source_basis_grading;;
open Source_value_scope;;
open Source_nat_invariant;;
open Source_nat_wf_invariant;;
open Source_native_certified_knot;;
open Source_semantic_services;;
open Source_knot_sound;;
let SOURCE_EMPTY_LOOKUP = prove
 (`(!c. Env_find Env_empty c=NONE) /\ (!n i. Env_findProj Env_empty n i=NONE)`,
  REWRITE_TAC[ENV_EMPTY;ENV_FIND;ENV_FINDPROJ;env_consts;env_tables;find_const;find_proj]);;
let SOURCE_EMPTY_IOTA = prove
 (`!mode r d e. source_runIota mode r Env_empty d e=INR NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RUN_IOTA;SOURCE_IOTA_REC] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn e`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_EMPTY_LOOKUP]);;
let SOURCE_EMPTY_INFER_PROJECTION = prove
 (`!sn i sub ty T. ~(source_inferProjection Env_empty sn i sub ty=INR T)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INFER_PROJECTION] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn ty`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_EMPTY_LOOKUP;SOURCE_FAIL;distinctness "sum"]);;
let SOURCE_EMPTY_REDUCE_PROJECTION = prove
 (`!mode r d sn i e out. ~(source_reduceProjCore mode r Env_empty d sn i e=INR(SOME out))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_REDUCE_PROJ_CORE;SOURCE_BIND_SUCCESS;SOURCE_EMPTY_LOOKUP;
    injectivity "sum";distinctness "option"]);;
let SOURCE_EMPTY_ETA = prove
 (`!r d a b. source_structEtaCert r Env_empty d a b=INR F`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_STRUCT_ETA_CERT;SOURCE_ETA_CTOR_SHAPE] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn a`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_EMPTY_LOOKUP]);;
let SOURCE_EMPTY_UNIT = prove
 (`!r d a b. ~(source_structUnitCert r Env_empty d a b=INR T)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_STRUCT_UNIT_CERT;SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `ta:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `wta:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn wta`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_EMPTY_LOOKUP;injectivity "sum"]);;
let SOURCE_EMPTY_CERTIFIED_SERVICES = prove
 (`!S cval phi. SetTheory S ==> source_certifiedEnvServices S cval Env_empty phi`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_CERTIFIED_ENV_SERVICES] THEN
  ASM_SIMP_TAC[SOURCE_GRADED_EMPTY;SOURCE_SCOPE_EMPTY;SOURCE_NAT_CERTIFIED_EMPTY;SOURCE_WF_CERTIFIED_EMPTY;
    natLit_wf;SOURCE_EMPTY_LOOKUP;distinctness "option";SOURCE_EMPTY_INFER_PROJECTION]);;
let SOURCE_EMPTY_RECURSIVE_SERVICES = prove
 (`!S cval phi mode r. source_recursiveServices S cval Env_empty phi mode r`,
  REWRITE_TAC[SOURCE_RECURSIVE_SERVICES;SOURCE_EMPTY_IOTA;SOURCE_EMPTY_REDUCE_PROJECTION;SOURCE_EMPTY_ETA;
    SOURCE_EMPTY_UNIT;injectivity "sum";distinctness "option"]);;
let SOURCE_EMPTY_HEREDITARY = prove
 (`!S cval phi. source_hereditaryServices S cval Env_empty phi`,
  REWRITE_TAC[SOURCE_HEREDITARY_SERVICES;SOURCE_EMPTY_RECURSIVE_SERVICES]);;
let SOURCE_EMPTY_KNOT = prove
 (`!S cval phi fuel mode. SetTheory S /\ source_verifiedChecks mode ==>
   source_callsSound S cval Env_empty phi(source_pureKnot mode fuel)`,
  MESON_TAC[SOURCE_NATIVE_CERTIFIED_KNOT;SOURCE_EMPTY_CERTIFIED_SERVICES;SOURCE_EMPTY_HEREDITARY]);;
let SOURCE_EMPTY_KNOT_FROM_CORE = prove
 (`!C cval phi fuel mode. SetTheoryCore(C:V set_core) /\ source_verifiedChecks mode ==>
   source_callsSound(ST_ops C)cval Env_empty phi(source_pureKnot mode fuel)`,
  MESON_TAC[ST_FROM_CORE;SOURCE_EMPTY_KNOT]);;
let source_empty_knot_theorems = [
 "SOURCE_EMPTY_LOOKUP",SOURCE_EMPTY_LOOKUP;
 "SOURCE_EMPTY_IOTA",SOURCE_EMPTY_IOTA;
 "SOURCE_EMPTY_INFER_PROJECTION",SOURCE_EMPTY_INFER_PROJECTION;
 "SOURCE_EMPTY_REDUCE_PROJECTION",SOURCE_EMPTY_REDUCE_PROJECTION;
 "SOURCE_EMPTY_ETA",SOURCE_EMPTY_ETA;
 "SOURCE_EMPTY_UNIT",SOURCE_EMPTY_UNIT;
 "SOURCE_EMPTY_CERTIFIED_SERVICES",SOURCE_EMPTY_CERTIFIED_SERVICES;
 "SOURCE_EMPTY_RECURSIVE_SERVICES",SOURCE_EMPTY_RECURSIVE_SERVICES;
 "SOURCE_EMPTY_HEREDITARY",SOURCE_EMPTY_HEREDITARY;
 "SOURCE_EMPTY_KNOT",SOURCE_EMPTY_KNOT;
 "SOURCE_EMPTY_KNOT_FROM_CORE",SOURCE_EMPTY_KNOT_FROM_CORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE EMPTY KNOT VERIFIED] %s\n%!" name)source_empty_knot_theorems;;
