(* The source's large-elimination guard retains each field either as a
   proof or literally as a result index. Universe instances of a non-Prop
   declaration that become zero are handled by its actual sort inequality. *)
open Con_leche;;
open Source_large_prop_runs;;
let SOURCE_FIELD_RECOVERY_CHECKED = new_recursive_definition list_RECURSION
 `(!r env phi d idxs. source_fieldRecoveryChecked r env phi d [] idxs <=> T) /\
  (!fv fvs r env phi d idxs. source_fieldRecoveryChecked r env phi d(CONS fv fvs)idxs <=>
   (?ty u. source_call_infer r env d(source_fvarTypeD fv)=INR ty /\
     source_ensureSort r env d ty=INR u /\ (Level_eval phi u=0 \/ MEM fv idxs)) /\
   source_fieldRecoveryChecked r env phi(SUC d)fvs idxs)`;;
let SOURCE_FIELD_RECOVERY_COMPONENTS = prove
 (`!fvs r env phi d idxs.
   (!j fv. source_nthOption fvs j=SOME fv ==>
    ?ty u. source_call_infer r env(d+j)(source_fvarTypeD fv)=INR ty /\
     source_ensureSort r env(d+j)ty=INR u /\ (Level_eval phi u=0 \/ MEM fv idxs)) ==>
   source_fieldRecoveryChecked r env phi d fvs idxs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_FIELD_RECOVERY_CHECKED] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL[`0`;`h:kexpr`]) THEN REWRITE_TAC[SOURCE_NTH_OPTION_CONS;ADD_CLAUSES];
    FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY X_GEN_TAC[`j:num`;`fv:kexpr`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`SUC j`;`fv:kexpr`]) THEN ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS;ADD_CLAUSES]]);;
let SOURCE_CHECKED_ZERO_FIELD_RECOVERY = prove
 (`!r env phi isProp s d fvs idxs us.
   source_checkStructFieldSortsI r env isProp T s d fvs idxs(LENGTH fvs)=INR us /\
   Level_eval phi s=0 ==>
   source_fieldRecoveryChecked r env phi d fvs idxs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_FIELD_RECOVERY_COMPONENTS THEN
  MAP_EVERY X_GEN_TAC[`j:num`;`fv:kexpr`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `j<LENGTH(fvs:kexpr list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  ASM_CASES_TAC `isProp:bool` THENL
   [MP_TAC(SPECL[`LENGTH(fvs:kexpr list)`;`r:source_calls`;`env:kenv`;`s:klevel`;`d:num`;
      `fvs:kexpr list`;`idxs:kexpr list`;`us:klevel list`;`j:num`]SOURCE_LARGE_PROP_FIELD_COMPONENT) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `fv':kexpr`(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `u:klevel`
      (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))) THEN
    SUBGOAL_THEN `fv':kexpr=fv` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC[`ty:kexpr`;`u:klevel`] THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `MEM(fv:kexpr)idxs` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL[`u:klevel`;`LZero`]UC_EQUIV_SOUND) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[];DISCH_THEN(MP_TAC o SPEC `phi:kname->num`) THEN REWRITE_TAC[LEVEL_EVAL]];
    MP_TAC(SPECL[`LENGTH(fvs:kexpr list)`;`r:source_calls`;`env:kenv`;`T`;`s:klevel`;`d:num`;
      `fvs:kexpr list`;`idxs:kexpr list`;`us:klevel list`;`j:num`]SOURCE_FIELD_SORTS_COMPONENT) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `fv':kexpr`(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `u:klevel` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `fv':kexpr=fv` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC[`ty:kexpr`;`u:klevel`] THEN ASM_REWRITE_TAC[] THEN
    DISJ1_TAC THEN MP_TAC(SPECL[`u:klevel`;`s:klevel`]UC_LEQ_SOUND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `phi:kname->num`) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[LE_ANTISYM;LE_0]]);;
let source_field_recovery_checks_theorems=[
 "SOURCE_FIELD_RECOVERY_COMPONENTS",SOURCE_FIELD_RECOVERY_COMPONENTS;
 "SOURCE_CHECKED_ZERO_FIELD_RECOVERY",SOURCE_CHECKED_ZERO_FIELD_RECOVERY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FIELD RECOVERY CHECKS VERIFIED] %s\n%!" name)source_field_recovery_checks_theorems;;
