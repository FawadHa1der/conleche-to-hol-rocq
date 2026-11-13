(* The actual post-normalization sort checks bound the same stored field
   telescope used by the constructor carrier. *)
open Con_leche;;
open Source_accepted_prior_fields;;
let SOURCE_OPEN_READ_CTOR_FIELDS = prove
 (`!n e d fvs body. source_frame d e /\ source_openPisAtFvars n e d=SOME(fvs,body) ==>
   source_readCtorFields d n e=source_readFields d(MAP source_fvarTypeD fvs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`d:num`;`n:num`;`e:kexpr`;`source_readFields d(MAP source_fvarTypeD fvs)`;`source_readAt(d+n)body`]SOURCE_READ_CTOR_EXACT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP] THEN ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH;SOURCE_OPEN_FIELDS_READING];
    MESON_TAC[]]);;
let SOURCE_ABS_CTOR_FIELDS_BOUND = prove
 (`!S cval env phi r ctx cv nf cs ks closed outs rho. SetTheory S /\ source_callsSound S cval env phi r /\
   source_framedTypeAt S cval env phi rho(source_hiAt ctx 0)closed /\ ~(Level_eval phi(source_ctxSort ctx)=0) /\
   source_checkAbsCtorSorts r env ctx(CONS(cv,nf)cs)(CONS(ks,closed)outs)=INR T ==>
   source_fieldBounds S cval env phi rho(Level_eval phi(source_ctxSort ctx))(source_readCtorFields(source_hiAt ctx 0)nf closed)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;
    `ks:source_nest_kind list`;`closed:kexpr`;`outs:(source_nest_kind list#kexpr)list`]SOURCE_ABS_CTOR_SORTS_HEAD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `body:kexpr`(X_CHOOSE_THEN `us:klevel list` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `~(uc_equiv(source_ctxSort ctx)LZero=SOME T)` ASSUME_TAC THENL
   [ASM_MESON_TAC[UC_EQUIV_SOUND;LEVEL_EVAL];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EQF_INTRO(ASSUME `~(uc_equiv(source_ctxSort ctx)LZero=SOME T)`)] ) THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=nf` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `source_fieldChecked r env(source_hiAt ctx 0)(source_ctxSort ctx)fvs` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FIELD_SORTS_CHECKED THEN MAP_EVERY EXISTS_TAC[`F`;`[]:kexpr list`;`us:klevel list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_readCtorFields(source_hiAt ctx 0)nf closed=source_readFields(source_hiAt ctx 0)(MAP source_fvarTypeD fvs)` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_OPEN_READ_CTOR_FIELDS THEN EXISTS_TAC `body:kexpr` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_OPEN_FIELDS_BOUNDS THEN MAP_EVERY EXISTS_TAC[`nf:num`;`r:source_calls`;`closed:kexpr`;`body:kexpr`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_CHECK_ABS_CTOR_SORTS_UNIT = prove
 (`!cs r env ctx qs x. source_checkAbsCtorSorts r env ctx cs qs=INR x ==> x=T`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `qs:(source_nest_kind list#kexpr)list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_CHECK_ABS_CTOR_SORTS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN ASM_MESON_TAC[]);;
let SOURCE_ABS_CTOR_SORTS_TAIL = prove
 (`!r env ctx c cs q qs. source_checkAbsCtorSorts r env ctx(CONS c cs)(CONS q qs)=INR T ==>
   source_checkAbsCtorSorts r env ctx cs qs=INR T`,
  REWRITE_TAC[SOURCE_CHECK_ABS_CTOR_SORTS;SOURCE_BIND_SUCCESS] THEN MESON_TAC[]);;
let SOURCE_ABS_CTOR_ROWS_BOUND = prove
 (`!cs qs S cval env phi r ctx rho. SetTheory S /\ source_callsSound S cval env phi r /\
   ALL2(\c q. source_framedTypeAt S cval env phi rho(source_hiAt ctx 0)(SND q))cs qs /\
   ~(Level_eval phi(source_ctxSort ctx)=0) /\ source_checkAbsCtorSorts r env ctx cs qs=INR T ==>
   ALL2(\c q. source_fieldBounds S cval env phi rho(Level_eval phi(source_ctxSort ctx))(source_readCtorFields(source_hiAt ctx 0)(SND c)(SND q)))cs qs`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `qs:(source_nest_kind list#kexpr)list`(cases "list")) THEN
  REWRITE_TAC[ALL2] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;
      `FST(h:constant_val#num)`;`SND(h:constant_val#num)`;`t:(constant_val#num)list`;`FST(a0:source_nest_kind list#kexpr)`;
      `SND(a0:source_nest_kind list#kexpr)`;`a1:(source_nest_kind list#kexpr)list`;`rho:num->V`]SOURCE_ABS_CTOR_FIELDS_BOUND) THEN ASM_REWRITE_TAC[PAIR];
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_ABS_CTOR_SORTS_TAIL]]);;
let SOURCE_ABS_CTOR_ALL_BOUND = prove
 (`!css outs S cval env phi r ctx rho. SetTheory S /\ source_callsSound S cval env phi r /\
   ALL2(ALL2(\c q. source_framedTypeAt S cval env phi rho(source_hiAt ctx 0)(SND q)))css outs /\
   ~(Level_eval phi(source_ctxSort ctx)=0) /\ source_checkAbsCtorSortsAll r env ctx css outs=INR T ==>
   ALL2(ALL2(\c q. source_fieldBounds S cval env phi rho(Level_eval phi(source_ctxSort ctx))(source_readCtorFields(source_hiAt ctx 0)(SND c)(SND q))))css outs`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `outs:((source_nest_kind list#kexpr)list)list`(cases "list")) THEN
  REWRITE_TAC[ALL2;SOURCE_CHECK_ABS_CTOR_SORTS_ALL;SOURCE_BIND_SUCCESS] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_ABS_CTOR_ROWS_BOUND THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_CHECK_ABS_CTOR_SORTS_UNIT];
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[]]);;
let source_recorded_field_bounds_theorems=[
 "SOURCE_CHECK_ABS_CTOR_SORTS_UNIT",SOURCE_CHECK_ABS_CTOR_SORTS_UNIT;
 "SOURCE_OPEN_READ_CTOR_FIELDS",SOURCE_OPEN_READ_CTOR_FIELDS;
 "SOURCE_ABS_CTOR_FIELDS_BOUND",SOURCE_ABS_CTOR_FIELDS_BOUND;
 "SOURCE_ABS_CTOR_SORTS_TAIL",SOURCE_ABS_CTOR_SORTS_TAIL;
 "SOURCE_ABS_CTOR_ROWS_BOUND",SOURCE_ABS_CTOR_ROWS_BOUND;
 "SOURCE_ABS_CTOR_ALL_BOUND",SOURCE_ABS_CTOR_ALL_BOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECORDED FIELD BOUNDS VERIFIED] %s\n%!" name)source_recorded_field_bounds_theorems;;
