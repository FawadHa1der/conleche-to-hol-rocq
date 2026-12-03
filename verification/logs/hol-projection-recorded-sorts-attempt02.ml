(* The stored field-sort index is the exact sort returned by the executed
   inference/sort checks. This includes both Prop flags and every large flag. *)
open Con_leche;;
open Source_syntax;;
open Source_lambda;;
open Source_block_telescope;;
open Source_inference;;
open Source_declaration_checks;;
open Source_block_constructors;;
open Source_field_sort_semantics;;
let SOURCE_RECORDED_FIELD_SORT_STEP = prove
 (`!n r env prop large s np fvs idxArgs us.
   source_checkStructFieldSortsI r env prop large s np fvs idxArgs(SUC n)=INR us ==>
   ?fv ty u rest. source_nthOption fvs n=SOME fv /\
    source_call_infer r env(np+n)(source_fvarTypeD fv)=INR ty /\
    source_ensureSort r env(np+n)ty=INR u /\
    source_checkStructFieldSortsI r env prop large s np fvs idxArgs n=INR rest /\
    us=APPEND rest[u]`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CHECK_FIELD_SORTS;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_RECORDED_FIELD_SORT_COMPONENT = prove
 (`!n r env prop large s np fvs idxArgs us j.
   source_checkStructFieldSortsI r env prop large s np fvs idxArgs n=INR us /\ j<n ==>
   ?fv ty. source_nthOption fvs j=SOME fv /\
    source_call_infer r env(np+j)(source_fvarTypeD fv)=INR ty /\
    source_ensureSort r env(np+j)ty=INR(EL j us)`,
  INDUCT_TAC THENL [REWRITE_TAC[LT];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "recorded_sort_ih") THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`n:num`;`r:source_calls`;`env:kenv`;`prop:bool`;`large:bool`;
    `s:klevel`;`np:num`;`fvs:kexpr list`;`idxArgs:kexpr list`;`us:klevel list`]
    SOURCE_RECORDED_FIELD_SORT_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `fv:kexpr`(X_CHOOSE_THEN `ty:kexpr`
    (X_CHOOSE_THEN `u:klevel`(X_CHOOSE_THEN `rest:klevel list` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `LENGTH(rest:klevel list)=n` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FIELD_SORTS_LENGTH];ALL_TAC] THEN
  ASM_CASES_TAC `j:num=n` THENL
   [MAP_EVERY EXISTS_TAC[`fv:kexpr`;`ty:kexpr`] THEN
    ASM_REWRITE_TAC[EL_APPEND;LT_REFL;SUB_REFL;EL;HD];
    SUBGOAL_THEN `j:num<n` ASSUME_TAC THENL [ASM_MESON_TAC[LT];ALL_TAC] THEN
    SUBGOAL_THEN `EL j(us:klevel list)=EL j rest` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[EL_APPEND];ALL_TAC] THEN
    USE_THEN "recorded_sort_ih" (MP_TAC o SPECL[`r:source_calls`;`env:kenv`;
      `prop:bool`;`large:bool`;`s:klevel`;`np:num`;`fvs:kexpr list`;
      `idxArgs:kexpr list`;`rest:klevel list`;`j:num`]) THEN ASM_REWRITE_TAC[]] THEN (fun g -> print_goal g; ALL_TAC g));;
let SOURCE_RECORDED_FIELD_UNIVERSE = prove
 (`!S cval env phi r n prop large s np fvs idxArgs us j fv Gamma rho.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_checkStructFieldSortsI r env prop large s np fvs idxArgs n=INR us /\ j<n /\
   source_nthOption fvs j=SOME fv /\
   source_iotaGood S cval env phi(np+j)Gamma rho(source_fvarTypeD fv) /\
   GSat S cval env Gamma phi rho ==>
   GradedDenoted S cval env(source_readAt(np+j)(source_fvarTypeD fv))phi rho /\
   st_mem S(interp S cval env(source_readAt(np+j)(source_fvarTypeD fv))phi rho)
    (st_typeU S(Level_eval phi(EL j us)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`n:num`;`r:source_calls`;`env:kenv`;`prop:bool`;`large:bool`;
    `s:klevel`;`np:num`;`fvs:kexpr list`;`idxArgs:kexpr list`;`us:klevel list`;`j:num`]
    SOURCE_RECORDED_FIELD_SORT_COMPONENT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fv':kexpr`(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `fv':kexpr=fv` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `r:source_calls`;`np+j`;`source_fvarTypeD fv`;`ty:kexpr`;`EL j(us:klevel list)`;
    `Gamma:kexpr list`;`rho:num->V`]SOURCE_CHECKED_FIELD_UNIVERSE) THEN ASM_REWRITE_TAC[]);;
let source_projection_recorded_sorts_theorems=[
 "SOURCE_RECORDED_FIELD_SORT_STEP",SOURCE_RECORDED_FIELD_SORT_STEP;
 "SOURCE_RECORDED_FIELD_SORT_COMPONENT",SOURCE_RECORDED_FIELD_SORT_COMPONENT;
 "SOURCE_RECORDED_FIELD_UNIVERSE",SOURCE_RECORDED_FIELD_UNIVERSE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION RECORDED SORTS VERIFIED] %s\n%!" name)source_projection_recorded_sorts_theorems;;
