(* Raw support of installed signatures, definition bodies and recursor RHSs.
   The support and execution environments remain distinct. *)
open Con_leche;;
open Source_resolution_knot;;
let SOURCE_INFO_RESOLVED = new_definition
 `source_infoResolved support ci <=> source_constsResolve support(cv_type(toConstantVal ci)) /\
   (!v. const_value ci=SOME v ==> source_constsResolve support v) /\
   (!cv mi rp rules. ci=CIRec cv mi rp rules ==> ALL(\rl. source_constsResolve support(rr_rhs rl))rules)`;;
let SOURCE_STORED_RESOLVED = new_definition
 `source_storedResolved support env <=> ALL(source_infoResolved support)(env_consts env)`;;
let SOURCE_NAMES_GROW = new_definition
 `source_namesGrow env out <=> !n. source_resolved env n ==> source_resolved out n`;;
let SOURCE_RESOLVE_NAMES_GROW = prove
 (`!e env out. source_namesGrow env out /\ source_constsResolve env e ==> source_constsResolve out e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CONSTS_RESOLVE;GSYM ALL_MEM;SOURCE_NAMES_GROW] THEN MESON_TAC[]);;
let SOURCE_NAMES_GROW_CONS = prove
 (`!env ci. source_namesGrow env(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REWRITE_TAC[SOURCE_NAMES_GROW;SOURCE_RESOLVED;ENV_FIND;env_consts;find_const] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"]);;
let SOURCE_NAMES_GROW_TABLES = prove
 (`!env tables. source_namesGrow env(MK_env(env_consts env)tables)`,
  REWRITE_TAC[SOURCE_NAMES_GROW;SOURCE_RESOLVED;ENV_FIND;env_consts]);;
let SOURCE_INFO_RESOLVED_GROW = prove
 (`!env out ci. source_namesGrow env out /\ source_infoResolved env ci ==> source_infoResolved out ci`,
  REWRITE_TAC[SOURCE_INFO_RESOLVED;GSYM ALL_MEM] THEN MESON_TAC[SOURCE_RESOLVE_NAMES_GROW]);;
let SOURCE_STORED_RESOLVED_GROW = prove
 (`!support out env. source_namesGrow support out /\ source_storedResolved support env ==> source_storedResolved out env`,
  REWRITE_TAC[SOURCE_STORED_RESOLVED;GSYM ALL_MEM] THEN MESON_TAC[SOURCE_INFO_RESOLVED_GROW]);;
let SOURCE_STORED_RESOLVED_EMPTY = prove
 (`!support. source_storedResolved support Env_empty`,
  REWRITE_TAC[SOURCE_STORED_RESOLVED;ENV_EMPTY;env_consts;ALL]);;
let SOURCE_STORED_RESOLVED_CONS = prove
 (`!support env ci. source_storedResolved support env /\ source_infoResolved support ci ==>
   source_storedResolved support(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REWRITE_TAC[SOURCE_STORED_RESOLVED;env_consts;ALL] THEN MESON_TAC[]);;
let SOURCE_STORED_RESOLVED_EXTEND = prove
 (`!env ci. source_storedResolved env env /\ source_infoResolved env ci ==>
   source_storedResolved(MK_env(CONS ci(env_consts env))(env_tables env))(MK_env(CONS ci(env_consts env))(env_tables env))`,
  MESON_TAC[SOURCE_STORED_RESOLVED_GROW;SOURCE_NAMES_GROW_CONS;SOURCE_STORED_RESOLVED_CONS]);;
let SOURCE_STORED_RESOLVED_TABLES = prove
 (`!support env tables. source_storedResolved support env ==> source_storedResolved support(MK_env(env_consts env)tables)`,
  REWRITE_TAC[SOURCE_STORED_RESOLVED;env_consts]);;
let SOURCE_STORED_RESOLVED_LOOKUP = prove
 (`!support env n ci. source_storedResolved support env /\ Env_find env n=SOME ci ==> source_infoResolved support ci`,
  REWRITE_TAC[SOURCE_STORED_RESOLVED;GSYM ALL_MEM] THEN MESON_TAC[SOURCE_ENV_FIND_MEMBER]);;
let SOURCE_STORED_RESOLVED_SERVICES = prove
 (`!support env. source_storedResolved support env ==> source_resolutionTypes support env /\
   source_resolutionValues support env /\ source_resolutionRules support env`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_RESOLUTION_TYPES;SOURCE_RESOLUTION_VALUES;SOURCE_RESOLUTION_RULES] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_MESON_TAC[SOURCE_STORED_RESOLVED_LOOKUP;SOURCE_INFO_RESOLVED;const_value]);;
let SOURCE_CHECKED_DEFINITION_RESOLVED = prove
 (`!r env cv value hint. source_checkConstantVal r env cv=INR T /\ source_checkValue r env cv value=INR T ==>
   source_infoResolved env(CIDefn cv value hint)`,
  REWRITE_TAC[SOURCE_INFO_RESOLVED;toConstantVal;const_value;injectivity "option";distinctness "constant_info"] THEN
  MESON_TAC[SOURCE_CHECK_CONSTANT_RUN;SOURCE_CHECK_VALUE_RUN]);;
let SOURCE_CHECKED_AXIOM_RESOLVED = prove
 (`!r env cv. source_checkConstantVal r env cv=INR T ==> source_infoResolved env(CIAxiom cv)`,
  REWRITE_TAC[SOURCE_INFO_RESOLVED;toConstantVal;const_value;distinctness "option";distinctness "constant_info"] THEN
  MESON_TAC[SOURCE_CHECK_CONSTANT_RUN]);;
let SOURCE_CHECKED_THEOREM_RESOLVED = prove
 (`!r env cv. source_checkConstantVal r env cv=INR T ==> source_infoResolved env(CIThm cv)`,
  REWRITE_TAC[SOURCE_INFO_RESOLVED;toConstantVal;const_value;distinctness "option";distinctness "constant_info"] THEN
  MESON_TAC[SOURCE_CHECK_CONSTANT_RUN]);;
let source_resolution_stored_theorems=[
 "SOURCE_RESOLVE_NAMES_GROW",SOURCE_RESOLVE_NAMES_GROW;
 "SOURCE_NAMES_GROW_CONS",SOURCE_NAMES_GROW_CONS;
 "SOURCE_NAMES_GROW_TABLES",SOURCE_NAMES_GROW_TABLES;
 "SOURCE_INFO_RESOLVED_GROW",SOURCE_INFO_RESOLVED_GROW;
 "SOURCE_STORED_RESOLVED_GROW",SOURCE_STORED_RESOLVED_GROW;
 "SOURCE_STORED_RESOLVED_EMPTY",SOURCE_STORED_RESOLVED_EMPTY;
 "SOURCE_STORED_RESOLVED_CONS",SOURCE_STORED_RESOLVED_CONS;
 "SOURCE_STORED_RESOLVED_EXTEND",SOURCE_STORED_RESOLVED_EXTEND;
 "SOURCE_STORED_RESOLVED_TABLES",SOURCE_STORED_RESOLVED_TABLES;
 "SOURCE_STORED_RESOLVED_LOOKUP",SOURCE_STORED_RESOLVED_LOOKUP;
 "SOURCE_STORED_RESOLVED_SERVICES",SOURCE_STORED_RESOLVED_SERVICES;
 "SOURCE_CHECKED_DEFINITION_RESOLVED",SOURCE_CHECKED_DEFINITION_RESOLVED;
 "SOURCE_CHECKED_AXIOM_RESOLVED",SOURCE_CHECKED_AXIOM_RESOLVED;
 "SOURCE_CHECKED_THEOREM_RESOLVED",SOURCE_CHECKED_THEOREM_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION STORED VERIFIED] %s\n%!" name)source_resolution_stored_theorems;;
