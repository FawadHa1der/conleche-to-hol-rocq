(* Eta metadata references constructors already present in its support.
   This syntactic invariant prevents fresh constants from activating an
   old dormant eta flag during a later constructor installation. *)
open Con_leche;;
let SOURCE_ETA_NAMES = new_definition
 `source_etaNames support env <=> !n cv caps.
   Env_find env n=SOME(CIIndAll cv caps) /\ caps_eta caps ==>
   ?ci. Env_find support(caps_etaCtor caps)=SOME ci`;;
let SOURCE_ETA_NAMES_EMPTY = prove
 (`!support. source_etaNames support Env_empty`,
  REWRITE_TAC[SOURCE_ETA_NAMES;ENV_EMPTY;ENV_FIND;env_consts;find_const;distinctness "option"]);;
let SOURCE_ETA_NAMES_GROW = prove
 (`!support next env. source_lookupGrowth support next /\ source_etaNames support env ==> source_etaNames next env`,
  REWRITE_TAC[SOURCE_ETA_NAMES;SOURCE_LOOKUP_GROWTH] THEN MESON_TAC[]);;
let SOURCE_ETA_NAMES_SAME_CONSTS = prove
 (`!support env out. env_consts out=env_consts env /\ source_etaNames support env ==> source_etaNames support out`,
  REWRITE_TAC[SOURCE_ETA_NAMES;ENV_FIND] THEN MESON_TAC[]);;
let SOURCE_ETA_NAMES_CONS = prove
 (`!support env ci. source_etaNames support env /\
   (!cv caps. ci=CIIndAll cv caps /\ caps_eta caps ==> ?v. Env_find support(caps_etaCtor caps)=SOME v) ==>
   source_etaNames support(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ETA_NAMES] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ENV_FIND;env_consts;find_const] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[injectivity "option"] THEN ASM_MESON_TAC[ENV_FIND]);;
let SOURCE_ETA_NAMES_NONIND = prove
 (`!support env ci. source_etaNames support env /\ (!cv caps. ~(ci=CIIndAll cv caps)) ==>
   source_etaNames support(MK_env(CONS ci(env_consts env))(env_tables env))`,
  MESON_TAC[SOURCE_ETA_NAMES_CONS]);;
let SOURCE_ETA_NAMES_FRESH_EXCLUSION = prove
 (`!support env n cv caps c. source_etaNames support env /\ Env_find env n=SOME(CIIndAll cv caps) /\
   caps_eta caps /\ Env_find support c=NONE ==> ~(caps_etaCtor caps=c)`,
  REWRITE_TAC[SOURCE_ETA_NAMES] THEN MESON_TAC[distinctness "option"]);;
let source_eta_names_theorems=[
 "SOURCE_ETA_NAMES_EMPTY",SOURCE_ETA_NAMES_EMPTY;
 "SOURCE_ETA_NAMES_GROW",SOURCE_ETA_NAMES_GROW;
 "SOURCE_ETA_NAMES_SAME_CONSTS",SOURCE_ETA_NAMES_SAME_CONSTS;
 "SOURCE_ETA_NAMES_CONS",SOURCE_ETA_NAMES_CONS;
 "SOURCE_ETA_NAMES_NONIND",SOURCE_ETA_NAMES_NONIND;
 "SOURCE_ETA_NAMES_FRESH_EXCLUSION",SOURCE_ETA_NAMES_FRESH_EXCLUSION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ETA NAMES VERIFIED] %s\n%!" name)source_eta_names_theorems;;
