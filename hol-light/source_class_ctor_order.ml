(* Constructor elaboration preserves the exact input record/count list;
   the final rule table can therefore use the same constructor positions. *)
open Con_leche;;
open Source_class_ctor_identity;;
let SOURCE_RESULT_MAPM_PROJECTION = prove
 (`!xs:A list. !f:A->source_error+B. !ys project:B->A.
   source_resultMapM f xs=INR ys /\ (!x y. MEM x xs /\ f x=INR y ==> project y=x) ==>
   MAP project ys=xs`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RESULT_MAP_M;injectivity "sum"] THEN STRIP_TAC THEN
    SUBST_ALL_TAC(SYM(ASSUME `([]:B list)=ys`)) THEN REWRITE_TAC[MAP];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RESULT_MAP_M;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `y:B`(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `more:B list` STRIP_ASSUME_TAC))) ASSUME_TAC) THEN
  SUBST_ALL_TAC(SYM(ASSUME `CONS(y:B)more=ys`)) THEN REWRITE_TAC[MAP] THEN
  SUBGOAL_THEN `(project:B->A)y=h` SUBST1_TAC THENL [ASM_MESON_TAC[MEM];ALL_TAC] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `f:A->source_error+B` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[MEM]);;
let SOURCE_CLASS_CTORS_METADATA = prove
 (`!r env p tys rd ms c cs out. source_classCtorsOf r env p tys rd ms c cs=INR out ==>
   MAP(\x. (source_ctorVal x,source_ctorNumFields x))out=cs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_CTORS_OF] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL[`cs:(constant_val#num)list`;`source_classCtorOf r env p tys rd ms c`;`out:source_class_ctor list`;
    `\x. (source_ctorVal x,source_ctorNumFields x)`]SOURCE_RESULT_MAPM_PROJECTION) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CLASS_CTOR_FIELDS;PAIR]);;
let SOURCE_CLASSES_CTORS_METADATA = prove
 (`!targets r env p tys rd ms c out. source_classesCtors r env p tys rd ms c targets=INR out ==>
   MAP(MAP(\x. (source_ctorVal x,source_ctorNumFields x)))out=MAP source_majorCtors targets`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASSES_CTORS;injectivity "sum"] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[MAP];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASSES_CTORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  DISCH_THEN(X_CHOOSE_THEN `xs:source_class_ctor list`(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `xss:(source_class_ctor list)list` STRIP_ASSUME_TAC))) THEN
  SUBST_ALL_TAC(SYM(ASSUME `CONS(xs:source_class_ctor list)xss=out`)) THEN REWRITE_TAC[MAP] THEN
  SUBGOAL_THEN `MAP(\x. (source_ctorVal x,source_ctorNumFields x))xs=source_majorCtors h` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_CLASS_CTORS_METADATA THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;`ms:source_target_major list`;`c:num`] THEN ASM_REWRITE_TAC[];
    AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;`ms:source_target_major list`;`SUC c`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_GENERATED_CTORS_METADATA = prove
 (`!r env p tys rd ms out c. source_classesCtors r env p tys rd ms 0 ms=INR out ==>
   MAP(\x. (source_ctorVal x,source_ctorNumFields x))(source_getDefault out c [])=
    source_majorCtors(source_getDefault ms c source_defaultMajor)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`ms:source_target_major list`;`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;
    `rd:source_class_read`;`ms:source_target_major list`;`0`;`out:(source_class_ctor list)list`]SOURCE_CLASSES_CTORS_METADATA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `LENGTH(out:(source_class_ctor list)list)=LENGTH(ms:source_target_major list)` ASSUME_TAC THENL
   [MP_TAC(AP_TERM `LENGTH:((constant_val#num)list)list->num`(ASSUME
     `MAP(MAP(\x. (source_ctorVal x,source_ctorNumFields x)))out=MAP source_majorCtors ms`)) THEN REWRITE_TAC[LENGTH_MAP];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_GET_DEFAULT] THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
   [MP_TAC(AP_TERM `EL c:((constant_val#num)list)list->(constant_val#num)list`(ASSUME
     `MAP(MAP(\x. (source_ctorVal x,source_ctorNumFields x)))out=MAP source_majorCtors ms`)) THEN ASM_SIMP_TAC[EL_MAP];
    REWRITE_TAC[MAP;SOURCE_DEFAULT_MAJOR;SOURCE_MAJORCTORS]]);;
let source_class_ctor_order_theorems=[
 "SOURCE_RESULT_MAPM_PROJECTION",SOURCE_RESULT_MAPM_PROJECTION;
 "SOURCE_CLASS_CTORS_METADATA",SOURCE_CLASS_CTORS_METADATA;
 "SOURCE_CLASSES_CTORS_METADATA",SOURCE_CLASSES_CTORS_METADATA;
 "SOURCE_GENERATED_CTORS_METADATA",SOURCE_GENERATED_CTORS_METADATA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Open theorem in "^name);
 Printf.printf "[SOURCE CLASS CTOR ORDER VERIFIED] %s\n%!" name)source_class_ctor_order_theorems;;
