(* A sequential view of the actual backward field-sort checker. Every
   component retains the exact infer, sort and universe-comparison runs. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
open Source_inference;;
open Source_block_telescope;;
open Source_block_constructors;;
open Source_field_sort_runs;;
let SOURCE_FIELD_CHECKED = new_recursive_definition list_RECURSION
 `(!r env d s. source_fieldChecked r env d s [] <=> T) /\
  (!fv fvs r env d s. source_fieldChecked r env d s(CONS fv fvs) <=>
   (?ty u. source_call_infer r env d(source_fvarTypeD fv)=INR ty /\
     source_ensureSort r env d ty=INR u /\ uc_leq u s=SOME T) /\
   source_fieldChecked r env(SUC d)s fvs)`;;
let SOURCE_NTH_OPTION_CONS = prove
 (`(!h:A. !t. source_nthOption(CONS h t)0=SOME h) /\
   (!h:A. !t j. source_nthOption(CONS h t)(SUC j)=source_nthOption t j)`,
  REWRITE_TAC[SOURCE_NTH_OPTION;LENGTH;LT_0;LT_SUC;EL;HD;TL]);;
let SOURCE_FIELD_CHECKED_COMPONENTS = prove
 (`!fvs r env d s.
   (!j fv. source_nthOption fvs j=SOME fv ==>
    ?ty u. source_call_infer r env(d+j)(source_fvarTypeD fv)=INR ty /\
      source_ensureSort r env(d+j)ty=INR u /\ uc_leq u s=SOME T) ==>
   source_fieldChecked r env d s fvs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_FIELD_CHECKED] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL[`0`;`h:kexpr`]) THEN
    REWRITE_TAC[SOURCE_NTH_OPTION_CONS;ADD_CLAUSES];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY X_GEN_TAC[`j:num`;`fv:kexpr`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`SUC j`;`fv:kexpr`]) THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS;ADD_CLAUSES]]);;
let SOURCE_FIELD_SORTS_CHECKED = prove
 (`!r env large s d fvs idxArgs us.
   source_checkStructFieldSortsI r env F large s d fvs idxArgs(LENGTH fvs)=INR us ==>
   source_fieldChecked r env d s fvs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_FIELD_CHECKED_COMPONENTS THEN
  MAP_EVERY X_GEN_TAC[`j:num`;`fv:kexpr`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `j<LENGTH(fvs:kexpr list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  MP_TAC(SPECL[`LENGTH(fvs:kexpr list)`;`r:source_calls`;`env:kenv`;`large:bool`;`s:klevel`;
    `d:num`;`fvs:kexpr list`;`idxArgs:kexpr list`;`us:klevel list`;`j:num`] SOURCE_FIELD_SORTS_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[injectivity "option"]);;
let source_field_checked_theorems = [
 "SOURCE_NTH_OPTION_CONS",SOURCE_NTH_OPTION_CONS;
 "SOURCE_FIELD_CHECKED_COMPONENTS",SOURCE_FIELD_CHECKED_COMPONENTS;
 "SOURCE_FIELD_SORTS_CHECKED",SOURCE_FIELD_SORTS_CHECKED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FIELD CHECKED VERIFIED] %s\n%!" name)source_field_checked_theorems;;
