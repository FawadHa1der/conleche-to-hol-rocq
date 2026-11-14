(* Preserve both alternatives in the actual large-Prop field guard.
   Only an empty result-index list rules out its index-recovery alternative. *)
open Con_leche;;
open Source_field_sort_runs;;
let SOURCE_LARGE_PROP_FIELD_STEP = prove
 (`!n r env s np fvs idxArgs us.
   source_checkStructFieldSortsI r env T T s np fvs idxArgs(SUC n)=INR us ==>
   ?fv ty u rest. source_nthOption fvs n=SOME fv /\
    source_call_infer r env(np+n)(source_fvarTypeD fv)=INR ty /\
    source_ensureSort r env(np+n)ty=INR u /\ (uc_equiv u LZero=SOME T \/ MEM fv idxArgs) /\
    source_checkStructFieldSortsI r env T T s np fvs idxArgs n=INR rest /\ us=APPEND rest[u]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_FIELD_SORTS;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;
    SOURCE_GUARD_RUN;injectivity "sum"] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_LARGE_PROP_FIELD_COMPONENT = prove
 (`!n r env s np fvs idxArgs us j.
   source_checkStructFieldSortsI r env T T s np fvs idxArgs n=INR us /\ j<n ==>
   ?fv ty u. source_nthOption fvs j=SOME fv /\
    source_call_infer r env(np+j)(source_fvarTypeD fv)=INR ty /\
    source_ensureSort r env(np+j)ty=INR u /\ (uc_equiv u LZero=SOME T \/ MEM fv idxArgs)`,
  INDUCT_TAC THENL [REWRITE_TAC[LT];ALL_TAC] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`n:num`;`r:source_calls`;`env:kenv`;`s:klevel`;`np:num`;`fvs:kexpr list`;
    `idxArgs:kexpr list`;`us:klevel list`]SOURCE_LARGE_PROP_FIELD_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `fv:kexpr`(X_CHOOSE_THEN `ty:kexpr`
    (X_CHOOSE_THEN `u:klevel`(X_CHOOSE_THEN `rest:klevel list`(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))) THEN
  ASM_CASES_TAC `j:num=n` THENL
   [MAP_EVERY EXISTS_TAC[`fv:kexpr`;`ty:kexpr`;`u:klevel`] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`s:klevel`;`np:num`;
      `fvs:kexpr list`;`idxArgs:kexpr list`;`rest:klevel list`;`j:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[LT]]);;
let SOURCE_PROOF_FIELD_CHECKED = new_recursive_definition list_RECURSION
 `(!r env d. source_proofFieldChecked r env d [] <=> T) /\
  (!fv fvs r env d. source_proofFieldChecked r env d(CONS fv fvs) <=>
   (?ty u. source_call_infer r env d(source_fvarTypeD fv)=INR ty /\
     source_ensureSort r env d ty=INR u /\ uc_equiv u LZero=SOME T) /\
   source_proofFieldChecked r env(SUC d)fvs)`;;
let SOURCE_PROOF_FIELD_CHECKED_COMPONENTS = prove
 (`!fvs r env d.
   (!j fv. source_nthOption fvs j=SOME fv ==>
     ?ty u. source_call_infer r env(d+j)(source_fvarTypeD fv)=INR ty /\
       source_ensureSort r env(d+j)ty=INR u /\ uc_equiv u LZero=SOME T) ==>
   source_proofFieldChecked r env d fvs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_PROOF_FIELD_CHECKED] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL[`0`;`h:kexpr`]) THEN REWRITE_TAC[SOURCE_NTH_OPTION_CONS;ADD_CLAUSES];
    FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY X_GEN_TAC[`j:num`;`fv:kexpr`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`SUC j`;`fv:kexpr`]) THEN ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS;ADD_CLAUSES]]);;
let SOURCE_NONINDEXED_LARGE_PROP_FIELDS = prove
 (`!r env s d fvs us.
   source_checkStructFieldSortsI r env T T s d fvs[](LENGTH fvs)=INR us ==>
   source_proofFieldChecked r env d fvs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_PROOF_FIELD_CHECKED_COMPONENTS THEN
  MAP_EVERY X_GEN_TAC[`j:num`;`fv:kexpr`] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`LENGTH(fvs:kexpr list)`;`r:source_calls`;`env:kenv`;`s:klevel`;`d:num`;
    `fvs:kexpr list`;`[]:kexpr list`;`us:klevel list`;`j:num`]SOURCE_LARGE_PROP_FIELD_COMPONENT) THEN
  ASM_REWRITE_TAC[MEM] THEN ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ASM_MESON_TAC[injectivity "option"]]);;
let source_large_prop_runs_theorems=[
 "SOURCE_LARGE_PROP_FIELD_STEP",SOURCE_LARGE_PROP_FIELD_STEP;
 "SOURCE_LARGE_PROP_FIELD_COMPONENT",SOURCE_LARGE_PROP_FIELD_COMPONENT;
 "SOURCE_PROOF_FIELD_CHECKED_COMPONENTS",SOURCE_PROOF_FIELD_CHECKED_COMPONENTS;
 "SOURCE_NONINDEXED_LARGE_PROP_FIELDS",SOURCE_NONINDEXED_LARGE_PROP_FIELDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE LARGE PROP RUNS VERIFIED] %s\n%!" name)source_large_prop_runs_theorems;;
