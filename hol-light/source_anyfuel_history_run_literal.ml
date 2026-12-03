(* Source-only same-statement consumer of the literal arbitrary-fuel graph/
   table connection. Each accepted declaration retains its own successful
   fuel, and history is proved along the actual mixed-fuel run. No common
   fuel or semantic callback is assumed. Uncompiled/unsealed. *)
(* Native-history induction follows the literal mixed-fuel execution. The
   prefix carries the same mode, and each cons supplies its own fuel. *)
open Con_leche;;
open Source_context_exact;;
open Source_fueled_run;;
open Source_anyfuel_prefix_step;;
open Source_anyfuel_full_declaration_literal;;
open Source_container_history_installed_state;;
open Source_table_records;;
open Source_builtin_initial;;
let SOURCE_ANYFUEL_HISTORY_RUN_EXTENSION_LITERAL = prove
 (`!tail S mode pins prefix fe cval blocks out.
   SetTheory S /\ source_verifiedChecks mode /\
   source_fueledRun mode pins prefix source_fullEmpty fe /\
   source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_fueledRun mode pins tail fe out ==>
   ?next nextBlocks. source_containerHistoryInstalledState S(source_flattenEnv out)next nextBlocks`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_FUELED_RUN_NIL] THEN MESON_TAC[];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "historyIH") THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (source_context_tactic(fun local -> MP_TAC(local `source_fueledRun mode pins(CONS h t)fe out`))) THEN
  REWRITE_TAC[SOURCE_FUELED_RUN_CONS] THEN
  DISCH_THEN(X_CHOOSE_THEN `fuel:num`(X_CHOOSE_THEN `mid:source_full_env` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL[`h:kdeclaration`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `fe:source_full_env`;`mid:source_full_env`;`mode:source_mode`;`fuel:num`;`pins:nat_pin_set list`;
    `prefix:kdeclaration list`;`blocks:source_lfp_datum list`]SOURCE_ANYFUEL_FULL_DECLARATION_LITERAL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `midval:kname->(kname->num)->V`
    (X_CHOOSE_THEN `midBlocks:source_lfp_datum list` ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_fueledRun mode pins(APPEND prefix[h])source_fullEmpty mid`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ANYFUEL_PREFIX_EXTEND];ALL_TAC] THEN
  USE_THEN "historyIH"(MP_TAC o SPECL[`S:st_ops`;`mode:source_mode`;`pins:nat_pin_set list`;
    `APPEND(prefix:kdeclaration list)[h]`;`mid:source_full_env`;
    `midval:kname->(kname->num)->V`;`midBlocks:source_lfp_datum list`;`out:source_full_env`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;
let SOURCE_ANYFUEL_HISTORY_RUN_LITERAL = prove
 (`!S mode pins ds out.
   SetTheory S /\ source_verifiedChecks mode /\
   source_fueledRun mode pins ds source_fullEmpty out ==>
   ?cval blocks. source_containerHistoryInstalledState S(source_flattenEnv out)cval blocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_flattenEnv source_fullEmpty=Env_empty` ASSUME_TAC THENL
   [MATCH_ACCEPT_TAC SOURCE_FLATTEN_FULL_EMPTY;ALL_TAC] THEN
  MP_TAC(SPECL[`ds:kdeclaration list`;`S:st_ops`;`mode:source_mode`;`pins:nat_pin_set list`;
    `[]:kdeclaration list`;`source_fullEmpty`;`\n:kname. \phi:kname->num. st_empty S`;
    `[]:source_lfp_datum list`;`out:source_full_env`]SOURCE_ANYFUEL_HISTORY_RUN_EXTENSION_LITERAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_FUELED_RUN_NIL] THEN
    MATCH_MP_TAC SOURCE_CONTAINER_HISTORY_INSTALLED_EMPTY THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[]]);;
let source_anyfuel_history_run_literal_theorems=[
 "SOURCE_ANYFUEL_HISTORY_RUN_EXTENSION_LITERAL",SOURCE_ANYFUEL_HISTORY_RUN_EXTENSION_LITERAL;
 "SOURCE_ANYFUEL_HISTORY_RUN_LITERAL",SOURCE_ANYFUEL_HISTORY_RUN_LITERAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL HISTORY RUN VERIFIED] %s\n%!" name)source_anyfuel_history_run_literal_theorems;;
