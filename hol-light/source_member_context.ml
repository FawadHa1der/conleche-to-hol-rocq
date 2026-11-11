(* Actual member-hole lists satisfy their exact annotated source context
   for every primitive family-space candidate. *)
open Con_leche;;
open Source_hole_annotations;;
open Source_hole_bindings;;
open Source_hole_binding_scope;;
open Source_hole_satisfaction;;
open Source_member_satisfaction;;
let SOURCE_ALL2_BY_INDEX = prove
 (`!xs:A list. !ys:B list. !P:A->B->bool.
   LENGTH xs=LENGTH ys /\ (!i. i<LENGTH xs ==> P(EL i xs)(EL i ys)) ==> ALL2 P xs ys`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:B list`(cases "list")) THEN
  REWRITE_TAC[LENGTH;ALL2;NOT_SUC;SUC_INJ] THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LT_SUC_LE;LE_0;EL;HD];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC i`) THEN ASM_REWRITE_TAC[LT_SUC;EL;TL]]);;
let SOURCE_MEMBER_HOLES_EL = prove
 (`!S cval env phi rho k ids iws X m. m<k ==>
   EL m(source_memberHoles S cval env phi rho k ids iws X)=
    source_holeFamily S cval env phi rho(ids m)(\ys. st_app S(X m)(source_tupW S(iws m)ys))`,
  SIMP_TAC[SOURCE_MEMBER_HOLES;EL_LIST_OF_SEQ]);;
let SOURCE_MEMBER_CONTEXT_GSAT = prove
 (`!ctx hs S cval env phi base values w ids iws X.
   SetTheory S /\ LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx /\
   source_boundVariables(source_ctxParams ctx) /\ source_nestHoles ctx=SOME hs /\
   GSat S cval env(source_variableContext(source_ctxParams ctx))phi(source_consValues values base) /\
   (!m cv caps. m<LENGTH(source_ctxNames ctx) /\
    source_ctxFind ctx(source_getDefault(source_ctxNames ctx)m NAnon)=SOME(CIIndAll cv caps) ==>
    ?opened tail fs s. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\
     source_openPisAtFvars(source_ctxNumParams ctx)(cv_type cv)0=SOME(opened,tail) /\
     source_stripPis(source_ctxNumParams ctx)(cv_type cv)=SOME(fs,source_mkPis(ids m)(ESort s)) /\
     source_gradedTy S cval env phi base(cv_type cv) /\
     source_spineFit S cval env phi base fs values /\ Level_eval phi s=w) /\
   c_inTupleSpace(st_core S)w(LENGTH(source_ctxNames ctx))
    (\j. source_fieldTower S cval env phi(source_consValues values base)(iws j)(ids j))X ==>
   GSat S cval env(source_variableContext(APPEND(source_ctxParams ctx)hs))phi
    (source_consValues(source_memberHoles S cval env phi(source_consValues values base)
      (LENGTH(source_ctxNames ctx))ids iws X)(source_consValues values base))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_HOLE_CONTEXT_GSAT THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_ALL2_BY_INDEX THEN
  ASM_REWRITE_TAC[LENGTH_MAP;SOURCE_MEMBER_HOLES_LENGTH] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_HOLES_LENGTH];ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `m<LENGTH(source_ctxNames ctx)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_HOLES_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`hs:kexpr list`;`m:num`] SOURCE_HOLE_ANNOTATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps`
   (X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `?opened tail fs s. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\
     source_openPisAtFvars(source_ctxNumParams ctx)(cv_type cv)0=SOME(opened,tail) /\
     source_stripPis(source_ctxNumParams ctx)(cv_type cv)=SOME(fs,source_mkPis((ids:num->kexpr list)m)(ESort s)) /\
     source_gradedTy S cval env phi base(cv_type cv) /\
     source_spineFit S cval env phi base fs values /\ Level_eval phi s=w`
    (X_CHOOSE_THEN `opened:kexpr list`(X_CHOOSE_THEN `tail:kexpr`(X_CHOOSE_THEN `fs:kexpr list`
      (X_CHOOSE_THEN `s:klevel` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame(LENGTH(source_ctxParams ctx))ty /\ source_knownVariables(source_ctxParams ctx)ty`
   STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_SPECIALIZE_BINDINGS THEN MAP_EVERY EXISTS_TAC[`source_ctxParams ctx`;`cv_type cv`] THEN
    ASM_SIMP_TAC[SOURCE_CLOSED_FRAME;SOURCE_KNOWN_CLOSED] THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    ASM_MESON_TAC[SOURCE_BOUND_VARIABLES_FRAME;SOURCE_BOUND_VARIABLES_SELF];ALL_TAC] THEN
  SUBGOAL_THEN `EL m(hs:kexpr list)=EFVar(source_ctxNumParams ctx+m)ty` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  ASM_SIMP_TAC[EL_MAP;SOURCE_FVAR_TYPE;SOURCE_MEMBER_HOLES_EL] THEN
  MP_TAC(SPECL[`source_ctxParams ctx`;`cv_type cv`;`ty:kexpr`;`source_ctxNumParams ctx`;
   `opened:kexpr list`;`tail:kexpr`;`fs:kexpr list`;`ids:num->kexpr list`;`s:klevel`;`S:st_ops`;
   `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`base:num->V`;`values:V list`;
   `w:num`;`LENGTH(source_ctxNames ctx)`;`iws:num->num`;`X:num->V`;`m:num`] SOURCE_SPECIALIZED_MEMBER_HOLE) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_member_context_theorems = [
 "SOURCE_ALL2_BY_INDEX",SOURCE_ALL2_BY_INDEX;
 "SOURCE_MEMBER_HOLES_EL",SOURCE_MEMBER_HOLES_EL;
 "SOURCE_MEMBER_CONTEXT_GSAT",SOURCE_MEMBER_CONTEXT_GSAT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE MEMBER CONTEXT VERIFIED] %s\n%!" name)source_member_context_theorems;;
