(* Fitted product arguments follow the original annotated opening trace,
   giving the named leaf its complete checker context in a candidate frame. *)
open Con_leche;;
open Source_positivity_opened_path;;
open Source_positivity_scoped_leaf;;
open Source_positivity_leaf_path_reading;;
open Source_constructor_reading_parts;;
open Source_telescope_read;;
open Source_type_context;;
open Source_semantic_services;;
open Source_hole_spines;;
let SOURCE_POS_OPENED_PATH_TELESCOPE = prove
 (`!r env ctx prog d e nf k leaf. source_posOpenedPath r env ctx prog d e nf k leaf ==>
   LENGTH(source_readCtorFields d k nf)=k /\
   source_readAt d nf=source_mkPis(source_readCtorFields d k nf)(source_readAt(d+k)leaf)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_posScopedPath ctx prog d nf(d+k)leaf` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_OPENED_PATH_SCOPED];ALL_TAC] THEN
  MP_TAC(ISPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`d:num`;`nf:kexpr`;`d+k`;`leaf:kexpr`]
   SOURCE_POS_LEAF_PATH_READING) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_POS_SCOPED_PATH_FRAME];ALL_TAC] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_POS_SCOPED_PATH_FRAME;SOURCE_FRAME;SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `tele:kexpr list` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `LENGTH(tele:kexpr list)=k` ASSUME_TAC THENL [ASM_MESON_TAC[EQ_ADD_LCANCEL];ALL_TAC] THEN
  MP_TAC(ISPECL[`d:num`;`k:num`;`nf:kexpr`;`tele:kexpr list`;`source_readAt(d+k)leaf`]SOURCE_READ_CTOR_EXACT) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC(K ALL_TAC)) THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let SOURCE_POS_OPENED_PATH_STEP_FIELDS = prove
 (`!r env ctx prog d e nb k leaf A.
   source_posOpenedPath r env ctx prog(SUC d)e nb k leaf ==>
   source_readCtorFields d(SUC k)(EForall A(source_abstract1 d 0 nb))=
    CONS(source_readAt d A)(source_readCtorFields(SUC d)k nb)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_fvarRange nb<=SUC d` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_OPENED_PATH_SCOPED;SOURCE_POS_SCOPED_PATH_FRAME;SOURCE_FRAME;SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
  MP_TAC(ISPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`SUC d`;
   `e:kexpr`;`nb:kexpr`;`k:num`;`leaf:kexpr`]SOURCE_POS_OPENED_PATH_TELESCOPE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`d:num`;`SUC k`;`EForall A(source_abstract1 d 0 nb)`;
   `CONS(source_readAt d A)(source_readCtorFields(SUC d)k nb)`;`source_readAt(SUC d+k)leaf`]SOURCE_READ_CTOR_EXACT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[LENGTH;SOURCE_READ_ABSTRACT_PI;SOURCE_MK_PIS];MESON_TAC[]]);;
let SOURCE_POS_OPENED_PATH_FRAMED = prove
 (`!r env ctx prog d e nf k leaf. source_posOpenedPath r env ctx prog d e nf k leaf ==>
   !S cval phi rho xs. SetTheory S /\ source_callsSound S cval env phi r /\
    source_framedTypeAt S cval env phi rho d e /\
    source_spineFit S cval env phi rho(source_readCtorFields d k nf)xs ==>
    source_framedTypeAt S cval env phi(source_consValues xs rho)(d+k)leaf`,
  MATCH_MP_TAC(derive_strong_induction(SOURCE_POS_OPENED_PATH_RULES,SOURCE_POS_OPENED_PATH_INDUCT)) THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `xs:V list=[]` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `source_spineFit S cval env phi rho(source_readCtorFields d 0 w)xs` THEN
      REWRITE_TAC[SOURCE_READ_CTOR_FIELDS;SOURCE_READ_CTOR_PARTS;SOURCE_STRIP_PIS;FST;SOURCE_SPINE_FIT];ALL_TAC] THEN
    REWRITE_TAC[SOURCE_CONS_VALUES;ADD_CLAUSES] THEN
    ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_RED;SOURCE_CALLS_SOUND];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `source_framedTypeAt S cval env phi rho d(EForall A B)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_RED;SOURCE_CALLS_SOUND];ALL_TAC] THEN
    SUBGOAL_THEN `source_readCtorFields d(SUC k)(EForall A(source_abstract1 d 0 nb))=
      CONS(source_readAt d A)(source_readCtorFields(SUC d)k nb)` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_POS_OPENED_PATH_STEP_FIELDS THEN MAP_EVERY EXISTS_TAC
       [`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
        `source_inst1(EFVar d A)0 B`;`leaf:kexpr`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `x:V`(X_CHOOSE_THEN `xr:V list` SUBST_ALL_TAC))
     (ISPEC `xs:V list`(cases "list")) THENL
     [ASM_MESON_TAC[SOURCE_SPINE_FIT_NIL];ALL_TAC] THEN
    SUBGOAL_THEN `st_mem S x(interp S cval env(source_readAt d A)phi rho) /\
      source_spineFit S cval env phi(vpush x rho)(source_readCtorFields(SUC d)k nb)xr` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_SPINE_FIT_CONS];ALL_TAC] THEN
    SUBGOAL_THEN `source_framedTypeAt S cval env phi(vpush x rho)(SUC d)(source_inst1(EFVar d A)0 B)` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_OPEN THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    REWRITE_TAC[SOURCE_CONS_VALUES;ADD_CLAUSES] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`vpush x rho`;`xr:V list`]) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES]]);;
let source_positivity_opened_path_typing_theorems=[
 "SOURCE_POS_OPENED_PATH_TELESCOPE",SOURCE_POS_OPENED_PATH_TELESCOPE;
 "SOURCE_POS_OPENED_PATH_STEP_FIELDS",SOURCE_POS_OPENED_PATH_STEP_FIELDS;
 "SOURCE_POS_OPENED_PATH_FRAMED",SOURCE_POS_OPENED_PATH_FRAMED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY OPENED PATH TYPING VERIFIED] %s\n%!" name)source_positivity_opened_path_typing_theorems;;
