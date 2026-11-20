(* The actual full-former abstraction preserves reading when its temporary
   variables carry the named former values. Binder bodies share the same
   concrete stack on both sides. *)
open Con_leche;;
open Source_target_params;;
open Source_free_replacement_reading;;
let SOURCE_TARGET_ABS_IMAGES = new_definition
 `source_targetAbsImages names us holes S cval env phi rho d <=> !n i.
   source_findIndex n names=SOME i ==>
   source_bvarBound(source_getDefault holes i(EConst n us))=0 /\
   interp S cval env(source_readAt d(source_getDefault holes i(EConst n us)))phi rho=
    interp S cval env(EConst n us)phi rho`;;
let SOURCE_TARGET_ABS_READING = prove
 (`!e names us holes S cval env phi rho d xs.
   source_targetAbsImages names us holes S cval env phi rho d ==>
   interp S cval env(source_closeN d(LENGTH xs)(source_targetAbs names us holes e))phi(source_consValues xs rho)=
    interp S cval env(source_closeN d(LENGTH xs)e)phi(source_consValues xs rho)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_TARGET_ABS;SOURCE_CLOSEN;interp];
    REWRITE_TAC[SOURCE_TARGET_ABS;SOURCE_CLOSEN;interp];
    REWRITE_TAC[SOURCE_TARGET_ABS;SOURCE_CLOSEN;interp];
    MAP_EVERY X_GEN_TAC[`n:kname`;`ls:klevel list`] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[SOURCE_TARGET_ABS] THEN COND_CASES_TAC THENL
     [ALL_TAC;REWRITE_TAC[SOURCE_CLOSEN;interp]] THEN
    SUBGOAL_THEN `ls:klevel list=us` SUBST_ALL_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `i:num` ASSUME_TAC)
      (ISPEC `source_findIndex (n:kname) names`(cases "option")) THEN
    ASM_REWRITE_TAC[SOURCE_CLOSEN;interp] THEN
    UNDISCH_TAC `source_targetAbsImages names us holes S cval env phi rho d` THEN
    REWRITE_TAC[SOURCE_TARGET_ABS_IMAGES] THEN DISCH_THEN(MP_TAC o SPECL[`n:kname`;`i:num`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[SOURCE_CLOSE_PREFIX_READ;interp];
    MAP_EVERY X_GEN_TAC[`a:kexpr`;`b:kexpr`] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[SOURCE_TARGET_ABS;SOURCE_CLOSEN;interp] THEN ASM_MESON_TAC[];
    MAP_EVERY X_GEN_TAC[`a:kexpr`;`b:kexpr`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dom_ih")(LABEL_TAC "body_ih")) THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[SOURCE_TARGET_ABS;SOURCE_CLOSEN;interp] THEN
    SUBGOAL_THEN `interp S cval env(source_closeN d(LENGTH xs)(source_targetAbs names us holes a))phi(source_consValues xs rho)=
      interp S cval env(source_closeN d(LENGTH xs)a)phi(source_consValues xs rho)` SUBST1_TAC THENL
     [USE_THEN "dom_ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:V` THEN
    REWRITE_TAC[SOURCE_CLOSE_STACK_APPEND] THEN USE_THEN "body_ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC[`a:kexpr`;`b:kexpr`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dom_ih")(LABEL_TAC "body_ih")) THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[SOURCE_TARGET_ABS;SOURCE_CLOSEN;interp] THEN
    SUBGOAL_THEN `interp S cval env(source_closeN d(LENGTH xs)(source_targetAbs names us holes a))phi(source_consValues xs rho)=
      interp S cval env(source_closeN d(LENGTH xs)a)phi(source_consValues xs rho)` SUBST1_TAC THENL
     [USE_THEN "dom_ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:V` THEN
    REWRITE_TAC[SOURCE_CLOSE_STACK_APPEND] THEN USE_THEN "body_ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC[`ty:kexpr`;`a:kexpr`;`b:kexpr`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ty_ih")(CONJUNCTS_THEN2 (LABEL_TAC "dom_ih")(LABEL_TAC "body_ih"))) THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_TARGET_ABS;SOURCE_CLOSEN;interp] THEN
    SUBGOAL_THEN `interp S cval env(source_closeN d(LENGTH xs)(source_targetAbs names us holes a))phi(source_consValues xs rho)=
      interp S cval env(source_closeN d(LENGTH xs)a)phi(source_consValues xs rho)` SUBST1_TAC THENL
     [USE_THEN "dom_ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    REWRITE_TAC[SOURCE_CLOSE_STACK_APPEND] THEN USE_THEN "body_ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_TARGET_ABS;SOURCE_CLOSEN;interp];
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[SOURCE_TARGET_ABS;SOURCE_CLOSEN;interp] THEN ASM_MESON_TAC[]]);;
let SOURCE_TARGET_ABS_READ_AT = prove
 (`!e names us holes S cval env phi rho d.
   source_targetAbsImages names us holes S cval env phi rho d ==>
   interp S cval env(source_readAt d(source_targetAbs names us holes e))phi rho=
    interp S cval env(source_readAt d e)phi rho`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`e:kexpr`;`names:kname list`;`us:klevel list`;`holes:kexpr list`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`d:num`;`[]:V list`]SOURCE_TARGET_ABS_READING) THEN
  ASM_REWRITE_TAC[LENGTH;SOURCE_CONS_VALUES;SOURCE_READ_AT]);;
let source_target_abs_reading_theorems=[
 "SOURCE_TARGET_ABS_READING",SOURCE_TARGET_ABS_READING;
 "SOURCE_TARGET_ABS_READ_AT",SOURCE_TARGET_ABS_READ_AT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE TARGET ABS READING VERIFIED] %s\n%!" name)source_target_abs_reading_theorems;;
