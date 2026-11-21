(* Opening an actually fitting parameter prefix preserves the annotated
   semantic frame for the remaining source telescope. *)
open Con_leche;;
open Source_opened_field_recovery;;
let SOURCE_OPENED_FRAMED_TYPE = prove
 (`!n S cval env phi rho e d fvs body xs.
   source_framedTypeAt S cval env phi rho d e /\
   source_openPisAtFvars n e d=SOME(fvs,body) /\
   source_spineFit S cval env phi rho(source_readFields d(MAP source_fvarTypeD fvs))xs ==>
   source_framedTypeAt S cval env phi(source_consValues xs rho)(d+n)body`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN STRIP_TAC THEN
    SUBGOAL_THEN `fvs:kexpr list=[]` SUBST_ALL_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MAP;SOURCE_READ_FIELDS;SOURCE_SPINE_FIT]) THEN
    ASM_MESON_TAC[SOURCE_CONS_VALUES;ADD_CLAUSES];ALL_TAC] THEN
  FIRST_X_ASSUM(fun ih -> REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;distinctness "option";SOURCE_OPTION_MAP_SOME;PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `q:kexpr list#kexpr` STRIP_ASSUME_TAC)ASSUME_TAC)) THEN
  SUBGOAL_THEN `fvs=CONS(EFVar d a0)(FST(q:kexpr list#kexpr))` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `x:V`(X_CHOOSE_THEN `xr:V list` SUBST_ALL_TAC))
    (ISPEC `xs:V list`(cases "list")) THENL
   [ASM_MESON_TAC[MAP;SOURCE_READ_FIELDS;SOURCE_SPINE_FIT_NIL];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAP;SOURCE_FVAR_TYPE;SOURCE_READ_FIELDS;SOURCE_SPINE_FIT_CONS]) THEN
  REWRITE_TAC[SOURCE_CONS_VALUES;ADD_CLAUSES] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`vpush x rho`;
    `source_inst1(EFVar d a0)0 a1`;`SUC d`;`FST(q:kexpr list#kexpr)`;`SND(q:kexpr list#kexpr)`;`xr:V list`]ih) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_OPEN];ASM_MESON_TAC[ADD_CLAUSES]]));;
let source_opened_framed_type_theorems=["SOURCE_OPENED_FRAMED_TYPE",SOURCE_OPENED_FRAMED_TYPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE OPENED FRAMED TYPE VERIFIED] %s\n%!" name)source_opened_framed_type_theorems;;
