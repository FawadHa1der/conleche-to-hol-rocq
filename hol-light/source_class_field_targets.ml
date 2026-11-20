(* Actual constructor field classification preserves properties of the
   recursive motive targets recorded by the source class reader. *)
open Con_leche;;
open Source_class_fields;;
let SOURCE_FIELD_TARGET = new_recursive_definition source_class_field_RECURSION
 `(!P:num->bool. source_fieldTarget P SourceFieldOrdinary <=> T) /\
  (!P:num->bool. !t tele. source_fieldTarget P(SourceFieldRecursive t tele) <=> P t)`;;
let SOURCE_CLASS_FIELD_PICK_TARGET = prove
 (`!rows:(num#num)list. !P:num->bool. !occ nf kind.
   ALL(\q. P(SND q))rows /\
   (match occ,rows with F,[] -> INR SourceFieldOrdinary
    | T,[(j,t)] -> INR(SourceFieldRecursive t nf)
    | _ -> source_fail SourceInvalid SourceNonValidOccurrence)=INR kind ==>
   source_fieldTarget P kind`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN BOOL_CASES_TAC `occ:bool` THEN
    REWRITE_TAC[SOURCE_FAIL;distinctness "sum";injectivity "sum";SOURCE_FIELD_TARGET] THEN MESON_TAC[SOURCE_FIELD_TARGET];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `h:num#num`(cases "prod")) THEN
  STRUCT_CASES_TAC(ISPEC `t:(num#num)list`(cases "list")) THEN BOOL_CASES_TAC `occ:bool` THEN
  REWRITE_TAC[SOURCE_FAIL;distinctness "sum";injectivity "sum";ALL;FST;SND] THEN MESON_TAC[SOURCE_FIELD_TARGET]);;
let SOURCE_CLASS_FIELDS_TARGETS = prove
 (`!fs p ihs i ks P. ALL(\q. P(SND q))ihs /\ source_classFieldsOf p ihs i fs=INR ks ==>
   ALL(source_fieldTarget P)ks`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_FIELDS_OF;injectivity "sum"] THEN MESON_TAC[ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_FIELDS_OF;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th)=`ks:source_class_field list`
    then SUBST_ALL_TAC(SYM th) else failwith "field list equation") THEN
  REWRITE_TAC[ALL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CLASS_FIELD_PICK_TARGET THEN
    MAP_EVERY EXISTS_TAC[`FILTER(\q:num#num. FST q=i)ihs`;`source_nestOcc(source_memberNames p)0 0(source_fvarTypeD h)`;
      `LENGTH(FST(source_piBinders(source_fvarTypeD h)))`] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[MEM_FILTER;ALL_MEM];
    FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC[`p:source_block_shape`;`ihs:(num#num)list`;`SUC i`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_CLASS_CTOR_TARGETS = prove
 (`!r env p tys rd ms c ca out P.
   source_classCtorOf r env p tys rd ms c ca=INR out /\
   (!s ihs. source_classMinorSlot rd c(cv_name(FST ca))=INR(s,ihs) ==> ALL(\q. P(SND q))ihs) ==>
   ALL(source_fieldTarget P)(source_ctorKinds out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_CTOR_OF;LET_DEF;LET_END_DEF;
    SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;injectivity "sum"] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th)=`out:source_class_ctor`
    then SUBST_ALL_TAC(SYM th) else failwith "output equation") THEN REWRITE_TAC[SOURCE_CTORKINDS] THEN
  FIRST_X_ASSUM(fun th -> let l,r=dest_eq(concl th) in let f,args=strip_comb l in
    if fst(dest_const f)="source_classFieldsOf" then
      ASSUME_TAC th THEN MP_TAC(SPECL[List.nth args 3;List.nth args 0;List.nth args 1;List.nth args 2;rand r;`P:num->bool`]
        SOURCE_CLASS_FIELDS_TARGETS)
    else failwith "class field run") THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[PAIR]);;
let source_class_field_targets_theorems=[
 "SOURCE_CLASS_FIELD_PICK_TARGET",SOURCE_CLASS_FIELD_PICK_TARGET;
 "SOURCE_CLASS_FIELDS_TARGETS",SOURCE_CLASS_FIELDS_TARGETS;
 "SOURCE_CLASS_CTOR_TARGETS",SOURCE_CLASS_CTOR_TARGETS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS FIELD TARGETS VERIFIED] %s\n%!" name)source_class_field_targets_theorems;;
