(* Grading of a dependent field is obtained only after its actual preceding
   values fit. This is the premise needed for sequential generated IHs. *)
open Con_leche;;
open Source_sequential_spine;;
open Source_normal_fields;;
open Source_reading_lift;;
let SOURCE_GOOD_FIELDS_PREFIX_GRADE = prove
 (`!fs S cval env phi rho i prior.
   source_goodFields S cval env phi rho fs /\ i<LENGTH fs /\
   source_spineFit S cval env phi rho(source_take i fs)prior ==>
   source_gradedTy S cval env phi(source_consValues prior rho)(EL i fs)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH;LT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THENL
   [REWRITE_TAC[SOURCE_TAKE_ZERO;SOURCE_SPINE_FIT;SOURCE_GOOD_FIELDS;EL;HD] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_CONS_VALUES];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `prior:V list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_TAKE;NOT_SUC;SUC_SUB1;SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS;
    SOURCE_GOOD_FIELDS;LENGTH;LT_SUC;EL;TL;SOURCE_CONS_VALUES] THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_BOUNDS_LIFT_GRADED = prove
 (`!d e xs S cval env phi rho. source_fvarRange e<=d /\ source_bvarBound e=0 ==>
   (source_gradedTy S cval env phi(source_consValues xs rho)(source_readAt(d+LENGTH xs)e) <=>
    source_gradedTy S cval env phi rho(source_readAt d e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`d:num`;`source_eraseFVarTys e`;`xs:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_HOLE_LIFT_GRADED) THEN
  ASM_REWRITE_TAC[SOURCE_ERASE_FRAME;SOURCE_READ_AT;SOURCE_ERASE_CLOSEN]);;
let SOURCE_GOOD_READ_FIELDS_PREFIX_GRADE = prove
 (`!fs d S cval env phi rho i prior.
   source_goodFields S cval env phi rho(source_readFields d fs) /\ i<LENGTH fs /\
   source_spineFit S cval env phi rho(source_take i(source_readFields d fs))prior ==>
   source_gradedTy S cval env phi(source_consValues prior rho)(source_readAt(d+i)(EL i fs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `EL i(source_readFields d fs)=source_readAt(d+i)(EL i fs)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`fs:kexpr list`;`d:num`;`i:num`;`EL i(fs:kexpr list)`]SOURCE_READ_FIELDS_NTH) THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION;SOURCE_READ_FIELDS_LENGTH;injectivity "option"];ALL_TAC] THEN
  MP_TAC(SPECL[`source_readFields d fs`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `rho:num->V`;`i:num`;`prior:V list`]SOURCE_GOOD_FIELDS_PREFIX_GRADE) THEN
  ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH]);;
let source_sequential_grading_theorems=[
 "SOURCE_GOOD_FIELDS_PREFIX_GRADE",SOURCE_GOOD_FIELDS_PREFIX_GRADE;
 "SOURCE_BOUNDS_LIFT_GRADED",SOURCE_BOUNDS_LIFT_GRADED;
 "SOURCE_GOOD_READ_FIELDS_PREFIX_GRADE",SOURCE_GOOD_READ_FIELDS_PREFIX_GRADE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SEQUENTIAL GRADING VERIFIED] %s\n%!" name)source_sequential_grading_theorems;;
