(* Successful source class-field classification cannot invent a recursive
   field when the normalized field domains contain no member occurrence. *)
open Con_leche;;
open Source_class_fields;;
let SOURCE_CLASS_FIELDS_ORDINARY = prove
 (`!fs p ihs i ks.
   ALL(\f. ~source_nestOcc(source_memberNames p)0 0(source_fvarTypeD f))fs /\
   source_classFieldsOf p ihs i fs=INR ks ==>
   ALL(\k. k=SourceFieldOrdinary)ks`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_FIELDS_OF;injectivity "sum"] THEN MESON_TAC[ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  UNDISCH_TAC `source_classFieldsOf p ihs i(CONS h t)=INR ks` THEN
  ASM_REWRITE_TAC[SOURCE_CLASS_FIELDS_OF;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `FILTER(\q:num#num. FST q=i)ihs`(cases "list")) THEN
  REWRITE_TAC[SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[ALL]);;
let SOURCE_CLASS_CTOR_ORDINARY = prove
 (`!r env p tys rd ms c ca out.
   source_classCtorOf r env p tys rd ms c ca=INR out /\
   (!e fvs res. MEM e(source_majorNfs(source_getDefault ms c source_defaultMajor)) /\
     source_nfCtor e=cv_name(FST ca) /\
     source_openPisAtFvars(SND ca)(source_nfType e)(source_bs_nP p+source_blockK p)=SOME(fvs,res) ==>
     ALL(\f. ~source_nestOcc(source_memberNames p)0 0(source_fvarTypeD f))fvs) ==>
   ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_CTOR_OF;LET_DEF;LET_END_DEF;
    SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;injectivity "sum"] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th)=`out:source_class_ctor`
    then SUBST_ALL_TAC(SYM th) else failwith "output equation") THEN
  REWRITE_TAC[SOURCE_CTORKINDS] THEN
  SUBGOAL_THEN `!e. source_nthOption(FILTER(\e. source_nfCtor e=cv_name(FST(ca:constant_val#num)))
     (source_majorNfs(source_getDefault ms c source_defaultMajor)))0=SOME e ==>
     MEM e(source_majorNfs(source_getDefault ms c source_defaultMajor)) /\ source_nfCtor e=cv_name(FST(ca:constant_val#num))` ASSUME_TAC THENL
   [MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL;MEM_FILTER];ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    let l,r=dest_eq(concl th) in let f,args=strip_comb l in
    if fst(dest_const f)="source_classFieldsOf" then
      ASSUME_TAC th THEN MP_TAC(SPECL[List.nth args 3;List.nth args 0;List.nth args 1;List.nth args 2;rand r]SOURCE_CLASS_FIELDS_ORDINARY)
    else failwith "class field run") THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[PAIR]);;
let source_class_ordinary_theorems=[
 "SOURCE_CLASS_FIELDS_ORDINARY",SOURCE_CLASS_FIELDS_ORDINARY;
 "SOURCE_CLASS_CTOR_ORDINARY",SOURCE_CLASS_CTOR_ORDINARY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CLASS ORDINARY VERIFIED] %s\n%!" name)source_class_ordinary_theorems;;
