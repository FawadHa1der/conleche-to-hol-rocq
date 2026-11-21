(* A checked large-elimination telescope has at most one fitting payload
   at a fixed result-index vector: proof fields are the proof point and
   every other field is recovered from an actual result index. *)
open Con_leche;;
open Source_field_recovery_checks;;
open Source_index_field_values;;
open Source_open_field_bounds;;
let SOURCE_FRAMED_EVALUATED_PROP = prove
 (`!S cval env phi r d A rho ty u.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_framedTypeAt S cval env phi rho d A /\
   source_call_infer r env d A=INR ty /\ source_ensureSort r env d ty=INR u /\ Level_eval phi u=0 ==>
   st_mem S(interp S cval env(source_readAt d A)phi rho)(st_univ S 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAMED_TYPE_AT] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `d:num`;`A:kexpr`;`ty:kexpr`;`u:klevel`;`Gamma:kexpr list`;`rho:num->V`]SOURCE_CHECKED_FIELD_UNIVERSE) THEN
  ASM_REWRITE_TAC[st_typeU] THEN MESON_TAC[]);;
let SOURCE_OPENED_FIELD_RECOVERY = prove
 (`!n S cval env phi r e d fvs body idxs rho xs ys.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_framedTypeAt S cval env phi rho d e /\
   source_openPisAtFvars n e d=SOME(fvs,body) /\ source_fieldRecoveryChecked r env phi d fvs idxs /\
   source_spineFit S cval env phi rho(source_readFields d(MAP source_fvarTypeD fvs))xs /\
   source_spineFit S cval env phi rho(source_readFields d(MAP source_fvarTypeD fvs))ys /\
   MAP(\a. interp S cval env(source_readAt(d+n)a)phi(source_consValues xs rho))idxs=
   MAP(\a. interp S cval env(source_readAt(d+n)a)phi(source_consValues ys rho))idxs ==>
   xs=ys`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN
    REPEAT STRIP_TAC THEN SUBGOAL_THEN `fvs:kexpr list=[]` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[];RULE_ASSUM_TAC(REWRITE_RULE[MAP;SOURCE_READ_FIELDS;SOURCE_SPINE_FIT]) THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  FIRST_X_ASSUM(fun ih -> REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;distinctness "option";SOURCE_OPTION_MAP_SOME;PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2(X_CHOOSE_THEN `q:kexpr list#kexpr` STRIP_ASSUME_TAC)STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `fvs=CONS(EFVar d a0)(FST(q:kexpr list#kexpr))` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `source_fieldRecoveryChecked r env phi d(CONS(EFVar d a0)(FST(q:kexpr list#kexpr)))idxs` THEN
  REWRITE_TAC[SOURCE_FIELD_RECOVERY_CHECKED;SOURCE_FVAR_TYPE] THEN
  DISCH_THEN(CONJUNCTS_THEN2(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `u:klevel`
    (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))ASSUME_TAC) THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `x:V`(X_CHOOSE_THEN `xr:V list` SUBST_ALL_TAC))
    (ISPEC `xs:V list`(cases "list")) THENL
   [ASM_MESON_TAC[MAP;SOURCE_READ_FIELDS;SOURCE_SPINE_FIT_NIL];ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `y:V`(X_CHOOSE_THEN `yr:V list` SUBST_ALL_TAC))
    (ISPEC `ys:V list`(cases "list")) THENL
   [ASM_MESON_TAC[MAP;SOURCE_READ_FIELDS;SOURCE_SPINE_FIT_NIL];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAP;SOURCE_FVAR_TYPE;SOURCE_READ_FIELDS;SOURCE_SPINE_FIT_CONS]) THEN
  SUBGOAL_THEN `LENGTH(FST(q:kexpr list#kexpr))=n` ASSUME_TAC THENL
   [MP_TAC(SPECL[`n:num`;`source_inst1(EFVar d a0)0 a1`;`SUC d`;`FST(q:kexpr list#kexpr)`;
      `SND(q:kexpr list#kexpr)`]SOURCE_OPEN_PIS_LENGTH) THEN ASM_REWRITE_TAC[PAIR];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(xr:V list)=n /\ LENGTH(yr:V list)=n` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL[`source_readFields(SUC d)(MAP source_fvarTypeD(FST(q:kexpr list#kexpr)))`;`S:st_ops`;
       `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`vpush x rho`;`xr:V list`]SOURCE_SPINE_FIT_LENGTH);
      MP_TAC(SPECL[`source_readFields(SUC d)(MAP source_fvarTypeD(FST(q:kexpr list#kexpr)))`;`S:st_ops`;
       `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`vpush y rho`;`yr:V list`]SOURCE_SPINE_FIT_LENGTH)] THEN
    ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `x:V=y` SUBST_ALL_TAC THENL
   [ASM_CASES_TAC `Level_eval phi u=0` THENL
     [SUBGOAL_THEN `st_mem S(interp S cval env(source_readAt d a0)phi rho)(st_univ S 0)` ASSUME_TAC THENL
       [MATCH_MP_TAC SOURCE_FRAMED_EVALUATED_PROP THEN
        MAP_EVERY EXISTS_TAC[`r:source_calls`;`ty:kexpr`;`u:klevel`] THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_DOMAIN THEN EXISTS_TAC `a1:kexpr` THEN ASM_REWRITE_TAC[];
        MP_TAC(SPECL[`S:st_ops`;`interp S cval env(source_readAt d a0)phi rho`]ST_MEM_UNIV_ZERO) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> MP_TAC(SPEC `x:V` th) THEN MP_TAC(SPEC `y:V` th)) THEN
        ASM_MESON_TAC[]];
      MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
        `rho:num->V`;`d:num`;`idxs:kexpr list`;`CONS(x:V)xr`;`CONS(y:V)yr`;`0`;`a0:kexpr`]
        SOURCE_RESULT_INDEX_FIELD_EQUAL) THEN
      ANTS_TAC THENL [RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN ASM_REWRITE_TAC[LENGTH;ADD_CLAUSES;LT_0] THEN ASM_MESON_TAC[];
        REWRITE_TAC[EL;HD]]];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES;SOURCE_CONS_VALUES]) THEN
  REWRITE_TAC[CONS_11] THEN MP_TAC(SPECL
   [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `source_inst1(EFVar d a0)0 a1`;`SUC d`;`FST(q:kexpr list#kexpr)`;`SND(q:kexpr list#kexpr)`;
    `idxs:kexpr list`;`vpush y rho`;`xr:V list`;`yr:V list`] ih) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PAIR;ADD_CLAUSES] THEN ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_OPEN];
    MESON_TAC[]]));;
let source_opened_field_recovery_theorems=[
 "SOURCE_FRAMED_EVALUATED_PROP",SOURCE_FRAMED_EVALUATED_PROP;
 "SOURCE_OPENED_FIELD_RECOVERY",SOURCE_OPENED_FIELD_RECOVERY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE OPENED FIELD RECOVERY VERIFIED] %s\n%!" name)source_opened_field_recovery_theorems;;
