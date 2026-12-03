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
(* Source-only draft. A successful fixed-core declaration fold supplies
   one reading for its installed history, graded model, projection laws,
   and every finite pure-knot service. The prefix theorem keeps the exact
   intermediate source environment and remaining run together.
   This does not assert refinement of the production cached checker. *)
open Con_leche;;
open Source_context_exact;;
open Graded_kernel;;
open Source_container_history_full_fold_runtime_joined;;
open Source_container_history_installed_state;;
open Source_container_history_state;;
open Source_container_history_services;;
open Source_structure_invariant;;
open Source_full_dispatch;;
open Source_inference;;
open Source_lambda;;
let SOURCE_CONTAINER_FULL_FOLD_WITNESS_RUNTIME_JOINED = prove
 (`!S mode pins ds out.
   SetTheory S /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR out ==>
   ?cval blocks.
    source_containerHistoryInstalledState S(source_flattenEnv out)cval blocks /\
    GradedEnvModel S(source_flattenEnv out)cval /\
    source_projectionTypes S cval(source_flattenEnv out) /\
    source_projectionFields S cval(source_flattenEnv out) /\
    (!phi fuel checks. source_verifiedChecks checks ==>
      source_callsSound S cval(source_flattenEnv out)phi(source_pureKnot checks fuel))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SOURCE_CONTAINER_HISTORY_FULL_FOLD_RUNTIME_JOINED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cval:kname->(kname->num)->V`
    (X_CHOOSE_THEN `blocks:source_lfp_datum list` ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  (source_context_tactic(fun source_assumption -> STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE]
    (source_assumption `source_containerHistoryInstalledState S(source_flattenEnv out)cval blocks`)))) THEN
  (source_context_tactic(fun source_assumption -> STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_CONTAINER_HISTORY_STATE;SOURCE_STRUCTURE_LAWS]
    (source_assumption `source_containerHistoryState S cval(source_flattenEnv out)`)))) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MAP_EVERY X_GEN_TAC[`phi:kname->num`;`fuel:num`;`checks:source_mode`] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;
    `source_flattenEnv out`;`phi:kname->num`]SOURCE_CONTAINER_HISTORY_STATE_KNOT) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL[`fuel:num`;`checks:source_mode`]) THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_CONTAINER_FULL_FOLD_PREFIX_WITNESS_RUNTIME_JOINED = prove
 (`!S mode pins prefix suffix out.
   SetTheory S /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty(APPEND prefix suffix)=INR out ==>
   ?mid cval blocks.
    source_checkFullFold(source_core mode)pins source_fullEmpty prefix=INR mid /\
    source_containerHistoryInstalledState S(source_flattenEnv mid)cval blocks /\
    GradedEnvModel S(source_flattenEnv mid)cval /\
    source_projectionTypes S cval(source_flattenEnv mid) /\
    source_projectionFields S cval(source_flattenEnv mid) /\
    (!phi fuel checks. source_verifiedChecks checks ==>
      source_callsSound S cval(source_flattenEnv mid)phi(source_pureKnot checks fuel)) /\
    source_checkFullFold(source_core mode)pins mid suffix=INR out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (source_context_tactic(fun source_assumption -> MP_TAC(source_assumption `source_checkFullFold(source_core mode)pins source_fullEmpty
    (APPEND prefix suffix)=INR out`))) THEN
  REWRITE_TAC[SOURCE_FULL_FOLD_APPEND;SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `mid:source_full_env` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`S:st_ops`;`mode:source_mode`;`pins:nat_pin_set list`;
    `prefix:kdeclaration list`;`mid:source_full_env`]SOURCE_CONTAINER_FULL_FOLD_WITNESS_RUNTIME_JOINED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cval:kname->(kname->num)->V`
    (X_CHOOSE_THEN `blocks:source_lfp_datum list` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`mid:source_full_env`;`cval:kname->(kname->num)->V`;
    `blocks:source_lfp_datum list`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_container_history_prefix_witness_runtime_joined_theorems=[
 "SOURCE_CONTAINER_FULL_FOLD_WITNESS_RUNTIME_JOINED",SOURCE_CONTAINER_FULL_FOLD_WITNESS_RUNTIME_JOINED;
 "SOURCE_CONTAINER_FULL_FOLD_PREFIX_WITNESS_RUNTIME_JOINED",SOURCE_CONTAINER_FULL_FOLD_PREFIX_WITNESS_RUNTIME_JOINED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then
 failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER PREFIX WITNESS CLAUSES VERIFIED] %s\n%!" name)
 source_container_history_prefix_witness_runtime_joined_theorems;;
