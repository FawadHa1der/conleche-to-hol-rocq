(* The actual target-major reader derives the complete syntactic inputs of
   generated signatures, including outside constructors and own-member bounds. *)
open Con_leche;;
open Source_class_argument_closure;;
open Source_container_signature_closure;;
let SOURCE_CLASS_INPUT_CLOSED = new_definition
 `source_classInputClosed n m <=>
   ALL(\e. source_bvarBound e=0)(source_majorArgs m) /\
   ALL(\ca. source_bvarBound(cv_type(FST ca))=0)(source_majorCtors m) /\
   (!t. source_majorMember m=SOME t ==> t<n)`;;
let SOURCE_TARGET_MAJOR_INPUTS_CLOSED = prove
 (`!env p ctors pfvs fvs ty m. source_envScoped env /\
   ALL(\e. source_bvarBound e=0)fvs /\
   ALL(ALL(\ca. source_bvarBound(cv_type(FST ca))=0))ctors /\
   source_targetMajorOf env p ctors pfvs fvs ty=INR m ==>
   source_classInputClosed(source_blockK p)m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_CLASS_INPUT_CLOSED] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_TARGET_MAJOR_ARGS_CLOSED];ALL_TAC] THEN
  UNDISCH_TAC `source_targetMajorOf env p ctors pfvs fvs ty=INR m` THEN
  REWRITE_TAC[SOURCE_TARGET_MAJOR_OF;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn ty`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_FAIL;distinctness "sum"] THEN
  (fun g->let t=find_term(fun t->try fst(dest_const(fst(strip_comb t)))="source_findIndex" with Failure _->false)(snd g) in
   STRUCT_CASES_TAC(ISPEC t(cases "option"))g) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;LET_DEF;LET_END_DEF;injectivity "sum"] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`m:source_target_major` then SUBST_ALL_TAC(SYM th) else failwith "major output") THEN
  REWRITE_TAC[SOURCE_MAJORCTORS;SOURCE_MAJORMEMBER;distinctness "option";injectivity "option"] THENL
   [ASM_MESON_TAC[SOURCE_TARGET_CONTAINER_TYPES_CLOSED;PAIR];
    CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_NTH_OPTION_ALL];
      REWRITE_TAC[SOURCE_BLOCK_K] THEN ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN]]]);;
let SOURCE_CLASS_MAJORS_INPUTS_CLOSED = prove
 (`!keys r env p ctors pfvs ms. source_envScoped env /\ ALL(\e. source_bvarBound e=0)pfvs /\
   ALL(ALL(\ca. source_bvarBound(cv_type(FST ca))=0))ctors /\
   source_classMajors r env p ctors pfvs keys=INR ms ==>
   ALL(source_classInputClosed(source_blockK p))ms`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASS_MAJORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL] THEN
  ASM_MESON_TAC[SOURCE_TARGET_MAJOR_INPUTS_CLOSED]);;
let SOURCE_BLOCK_CLASS_INPUTS_CLOSED = prove
 (`!r env p params ctors rd ms. source_envScoped env /\ ALL(\e. source_bvarBound e=0)params /\
   ALL(ALL(\ca. source_bvarBound(cv_type(FST ca))=0))ctors /\
   source_checkBlockClasses r env p params ctors=INR(rd,ms) ==>
   ALL(source_classInputClosed(source_blockK p))ms`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN] THEN MESON_TAC[SOURCE_CLASS_MAJORS_INPUTS_CLOSED]);;
let SOURCE_MAJOR_WITH_NFS_INPUT_CLOSED = prove
 (`!m es n. source_classInputClosed n(source_majorWithNfs m es) <=> source_classInputClosed n m`,
  REWRITE_TAC[SOURCE_CLASS_INPUT_CLOSED;SOURCE_MAJOR_WITH_NFS_FIELDS]);;
let SOURCE_CLASSES_NFS_INPUTS_CLOSED = prove
 (`!ms r env p tys tbl out n. ALL(source_classInputClosed n)ms /\
   source_classesNfs r env p tys tbl ms=INR out ==> ALL(source_classInputClosed n)out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;ALL;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[ALL;SOURCE_MAJOR_WITH_NFS_INPUT_CLOSED] THEN ASM_MESON_TAC[]);;
let SOURCE_RESULT_MAPM_ALL = prove
 (`!xs:A list. !f:A->source_error+B. !ys P. source_resultMapM f xs=INR ys /\
   (!x y. MEM x xs /\ f x=INR y ==> P y) ==> ALL P ys`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_RESULT_MAP_M;injectivity "sum"] THEN MESON_TAC[ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RESULT_MAP_M;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`ys:B list` then SUBST_ALL_TAC(SYM th) else failwith "map output") THEN
  ASM_REWRITE_TAC[ALL] THEN ASM_MESON_TAC[MEM]);;
let source_class_input_closure_theorems=[
 "SOURCE_TARGET_MAJOR_INPUTS_CLOSED",SOURCE_TARGET_MAJOR_INPUTS_CLOSED;
 "SOURCE_CLASS_MAJORS_INPUTS_CLOSED",SOURCE_CLASS_MAJORS_INPUTS_CLOSED;
 "SOURCE_BLOCK_CLASS_INPUTS_CLOSED",SOURCE_BLOCK_CLASS_INPUTS_CLOSED;
 "SOURCE_MAJOR_WITH_NFS_INPUT_CLOSED",SOURCE_MAJOR_WITH_NFS_INPUT_CLOSED;
 "SOURCE_CLASSES_NFS_INPUTS_CLOSED",SOURCE_CLASSES_NFS_INPUTS_CLOSED;
 "SOURCE_RESULT_MAPM_ALL",SOURCE_RESULT_MAPM_ALL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CLASS INPUT CLOSURE VERIFIED] %s\n%!" name)source_class_input_closure_theorems;;
