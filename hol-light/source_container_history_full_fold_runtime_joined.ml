(* Source-only connection through concrete quotient/native execution consumers. *)
(* Source-only downstream connection to the joint concrete table invariant.
   All original HOL quotations are unchanged; not compiled or kernel checked. *)
(* Source-only checked-context integration. Original HOL quotations are
   unchanged; explicit premises come from the actual local context.
   No compiler/kernel execution or endpoint closure is claimed. *)
(* Source-only connection through concrete static/table input proofs.
   All HOL quotations are unchanged. This derivative is uncompiled/unsealed. *)
(* Source-only separately named composition through the explicit graph-kit
   clauses adapter. Original archived source and every HOL statement remain
   unchanged; only OCaml provider/theorem bindings and export labels differ.
   This file has not been compiled or executed. *)
(* The actual source fold carries its accepted prefix and constructed
   native history together. The induction has no declaration callback. *)
open Con_leche;;
open Source_context_exact;;
open Source_container_history_full_declaration_runtime_joined;;
open Source_container_history_installed_state;;
open Source_full_dispatch;;
open Source_table_records;;
open Source_inference;;
open Source_lambda;;
open Source_builtin_initial;;
let SOURCE_CONTAINER_HISTORY_FULL_FOLD_EXTENSION_RUNTIME_JOINED = prove
 (`!tail S mode pins prefix fe cval blocks out.
   SetTheory S /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty prefix=INR fe /\
   source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_checkFullFold(source_core mode)pins fe tail=INR out ==>
   ?next nextBlocks. source_containerHistoryInstalledState S(source_flattenEnv out)next nextBlocks`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;injectivity "sum"] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (source_context_tactic(fun source_assumption -> MP_TAC(source_assumption `source_checkFullFold(source_core mode)pins fe(CONS h t)=INR out`))) THEN
  REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `mid:source_full_env` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`h:kdeclaration`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `fe:source_full_env`;`mid:source_full_env`;`mode:source_mode`;`pins:nat_pin_set list`;
    `prefix:kdeclaration list`;`blocks:source_lfp_datum list`]SOURCE_CONTAINER_HISTORY_FULL_DECLARATION_RUNTIME_JOINED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `midval:kname->(kname->num)->V`
    (X_CHOOSE_THEN `midBlocks:source_lfp_datum list` ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_checkFullFold(source_core mode)pins source_fullEmpty(APPEND prefix[h])=INR mid`
    ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_FULL_FOLD_APPEND;SOURCE_CHECK_FULL_FOLD;SOURCE_BIND_INR];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`mode:source_mode`;`pins:nat_pin_set list`;
    `APPEND(prefix:kdeclaration list)[h]`;`mid:source_full_env`;
    `midval:kname->(kname->num)->V`;`midBlocks:source_lfp_datum list`;`out:source_full_env`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;
let SOURCE_CONTAINER_HISTORY_FULL_FOLD_RUNTIME_JOINED = prove
 (`!S mode pins ds out.
   SetTheory S /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR out ==>
   ?cval blocks. source_containerHistoryInstalledState S(source_flattenEnv out)cval blocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_flattenEnv source_fullEmpty=Env_empty` ASSUME_TAC THENL
   [MATCH_ACCEPT_TAC SOURCE_FLATTEN_FULL_EMPTY;ALL_TAC] THEN
  MP_TAC(SPECL[`ds:kdeclaration list`;`S:st_ops`;`mode:source_mode`;`pins:nat_pin_set list`;
    `[]:kdeclaration list`;`source_fullEmpty`;`\n:kname. \phi:kname->num. st_empty S`;
    `[]:source_lfp_datum list`;`out:source_full_env`]SOURCE_CONTAINER_HISTORY_FULL_FOLD_EXTENSION_RUNTIME_JOINED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_CHECK_FULL_FOLD] THEN
    MATCH_MP_TAC SOURCE_CONTAINER_HISTORY_INSTALLED_EMPTY THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[]]);;
let source_container_history_full_fold_runtime_joined_theorems=[
 "SOURCE_CONTAINER_HISTORY_FULL_FOLD_EXTENSION_RUNTIME_JOINED",SOURCE_CONTAINER_HISTORY_FULL_FOLD_EXTENSION_RUNTIME_JOINED;
 "SOURCE_CONTAINER_HISTORY_FULL_FOLD_RUNTIME_JOINED",SOURCE_CONTAINER_HISTORY_FULL_FOLD_RUNTIME_JOINED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FULL FOLD HISTORY CLAUSES VERIFIED] %s\n%!" name)source_container_history_full_fold_runtime_joined_theorems;;
