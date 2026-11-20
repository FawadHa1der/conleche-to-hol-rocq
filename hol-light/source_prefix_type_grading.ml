(* The checked prefix telescope grades its original binder type at the full
   fitting prefix. This strengthens value membership without an inversion
   of function-space membership. *)
open Con_leche;;
open Source_sequential_grading;;
open Source_prefix_read_bounds;;
let SOURCE_GOOD_FITTED_FIELD_GRADE = prove
 (`!fs S cval env phi rho xs i. source_goodFields S cval env phi rho fs /\
   source_spineFit S cval env phi rho fs xs /\ i<LENGTH fs ==>
   source_gradedTy S cval env phi(source_consValues(source_take i xs)rho)(EL i fs)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH;LT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS;SOURCE_GOOD_FIELDS] THEN
  STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
  REWRITE_TAC[EL;HD;TL;SOURCE_TAKE;NOT_SUC;SUC_SUB1;SOURCE_CONS_VALUES;LENGTH;LT_SUC] THEN
  ASM_MESON_TAC[]);;
let SOURCE_PREFIX_GRADING_WEAKEN = prove
 (`!xs S cval env phi rho i ty. i<=LENGTH(xs:V list) /\ source_fvarRange ty<=i /\ source_bvarBound ty=0 ==>
   (source_gradedTy S cval env phi(source_consValues xs rho)(source_readAt(LENGTH xs)ty) <=>
    source_gradedTy S cval env phi(source_consValues(source_take i xs)rho)(source_readAt i ty))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(source_take i(xs:V list))=i` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_TAKE_LENGTH_EQ];ALL_TAC] THEN
  SUBGOAL_THEN `i+LENGTH(source_drop i(xs:V list))=LENGTH xs` ASSUME_TAC THENL
   [MP_TAC(AP_TERM `LENGTH:V list->num`(ISPECL[`xs:V list`;`i:num`]SOURCE_TAKE_DROP)) THEN ASM_REWRITE_TAC[LENGTH_APPEND];ALL_TAC] THEN
  MP_TAC(SPECL[`i:num`;`ty:kexpr`;`source_drop i(xs:V list)`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`source_consValues(source_take i(xs:V list))rho`]SOURCE_BOUNDS_LIFT_GRADED) THEN
  ASM_REWRITE_TAC[GSYM SOURCE_CONS_VALUES_APPEND;SOURCE_TAKE_DROP]);;
let SOURCE_FULL_PREFIX_TYPE_GRADED = prove
 (`!pre S cval env phi rho xs i.
   source_rawFieldFrames 0(MAP source_eraseFVarTys pre) /\
   source_goodFields S cval env phi rho(source_readFields 0 pre) /\
   source_spineFit S cval env phi rho(source_readFields 0 pre)xs /\ i<LENGTH pre ==>
   source_gradedTy S cval env phi(source_consValues xs rho)(source_readAt(LENGTH pre)(EL i pre))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`pre:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `rho:num->V`;`xs:V list`;`i:num`]SOURCE_FULL_PREFIX_READING_ENTRY) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(xs:V list)=LENGTH(pre:kexpr list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH;SOURCE_READ_FIELDS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`xs:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `i:num`;`EL i(pre:kexpr list)`]SOURCE_PREFIX_GRADING_WEAKEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[LT_IMP_LE];DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `EL i(source_readFields 0 pre)=source_readAt i(EL i pre)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`pre:kexpr list`;`0`;`i:num`;`EL i(pre:kexpr list)`]SOURCE_READ_FIELDS_NTH) THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION;SOURCE_READ_FIELDS_LENGTH;ADD_CLAUSES;injectivity "option"];ALL_TAC] THEN
  MP_TAC(SPECL[`source_readFields 0 pre`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `rho:num->V`;`xs:V list`;`i:num`]SOURCE_GOOD_FITTED_FIELD_GRADE) THEN ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH]);;
let source_prefix_type_grading_theorems=[
 "SOURCE_GOOD_FITTED_FIELD_GRADE",SOURCE_GOOD_FITTED_FIELD_GRADE;
 "SOURCE_PREFIX_GRADING_WEAKEN",SOURCE_PREFIX_GRADING_WEAKEN;
 "SOURCE_FULL_PREFIX_TYPE_GRADED",SOURCE_FULL_PREFIX_TYPE_GRADED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PREFIX TYPE GRADING VERIFIED] %s\n%!" name)source_prefix_type_grading_theorems;;
