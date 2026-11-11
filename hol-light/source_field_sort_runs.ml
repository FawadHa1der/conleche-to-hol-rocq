(* Every checked ordinary field has an actual inference/sort witness and
   the source universe comparison. These are extracted from the backward
   field loop, not supplied as independent semantic bounds. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
open Source_inference;;
open Source_declaration_checks;;
open Source_block_telescope;;
open Source_block_constructors;;
let SOURCE_FIELD_SORTS_STEP = prove
 (`!n r env large s np fvs idxArgs us.
   source_checkStructFieldSortsI r env F large s np fvs idxArgs(SUC n)=INR us ==>
   ?fv ty u rest. source_nthOption fvs n=SOME fv /\
    source_call_infer r env(np+n)(source_fvarTypeD fv)=INR ty /\
    source_ensureSort r env(np+n)ty=INR u /\ uc_leq u s=SOME T /\
    source_checkStructFieldSortsI r env F large s np fvs idxArgs n=INR rest /\ us=APPEND rest[u]`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CHECK_FIELD_SORTS;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[SOURCE_LIFT_FUELED_TRUE]);;
let SOURCE_FIELD_SORTS_COMPONENT = prove
 (`!n r env large s np fvs idxArgs us j.
   source_checkStructFieldSortsI r env F large s np fvs idxArgs n=INR us /\ j<n ==>
   ?fv ty u. source_nthOption fvs j=SOME fv /\
    source_call_infer r env(np+j)(source_fvarTypeD fv)=INR ty /\
    source_ensureSort r env(np+j)ty=INR u /\ uc_leq u s=SOME T`,
  INDUCT_TAC THENL [REWRITE_TAC[LT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`n:num`;`r:source_calls`;`env:kenv`;`large:bool`;`s:klevel`;`np:num`;
    `fvs:kexpr list`;`idxArgs:kexpr list`;`us:klevel list`] SOURCE_FIELD_SORTS_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `fv:kexpr`(X_CHOOSE_THEN `ty:kexpr`
    (X_CHOOSE_THEN `u:klevel`(X_CHOOSE_THEN `rest:klevel list` STRIP_ASSUME_TAC)))) THEN
  ASM_CASES_TAC `j:num=n` THENL
   [MAP_EVERY EXISTS_TAC[`fv:kexpr`;`ty:kexpr`;`u:klevel`] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`large:bool`;`s:klevel`;`np:num`;
      `fvs:kexpr list`;`idxArgs:kexpr list`;`rest:klevel list`;`j:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[LT]]);;
let source_field_sort_runs_theorems = [
 "SOURCE_FIELD_SORTS_STEP",SOURCE_FIELD_SORTS_STEP;
 "SOURCE_FIELD_SORTS_COMPONENT",SOURCE_FIELD_SORTS_COMPONENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FIELD SORT RUNS VERIFIED] %s\n%!" name)source_field_sort_runs_theorems;;
