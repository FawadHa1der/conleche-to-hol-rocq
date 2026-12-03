(* Every generated class retains the exact filter run that produced its
   normalized constructor rows. Selection is derived from classesNfs. *)
open Con_leche;;
open Source_syntax;;
open Source_lambda;;
open Source_class_targets;;
open Source_target_major_nfs_member;;
let SOURCE_CLASSES_NFS_FILTER_RUNS = prove
 (`!ms r env p tys tbl out.
   source_classesNfs r env p tys tbl ms=INR out ==>
   ALL(\m. source_targetMajorNfs r env p tys(source_majorOpeners m)(source_majorLevels m)
     (source_majorArgs m)(source_majorCtors m)tbl=INR(source_majorNfs m))out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;injectivity "sum"] THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in
   if b=`out:source_target_major list` then SUBST_ALL_TAC(SYM th) else failwith "class output") THEN
  REWRITE_TAC[ALL;SOURCE_MAJOR_WITH_NFS_FIELDS] THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
let SOURCE_GENERATED_CLASS_NF_MEMBER = prove
 (`!ms r env p tys tbl out major e.
   source_classesNfs r env p tys tbl ms=INR out /\ MEM major out ==>
   (MEM e(source_majorNfs major) <=> MEM e tbl /\
    EX(\c. cv_name(FST c)=source_nfCtor e)(source_majorCtors major) /\
    source_targetClassMatch r env p tys(source_majorOpeners major)(source_majorLevels major)
     (source_majorArgs major)(source_nfLevels e)(source_nfArgs e)=INR T)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ms:source_target_major list`;`r:source_calls`;`env:kenv`;`p:source_block_shape`;
   `tys:kexpr list`;`tbl:source_nest_ctor_nf list`;`out:source_target_major list`]SOURCE_CLASSES_NFS_FILTER_RUNS) THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `major:source_target_major`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`tbl:source_nest_ctor_nf list`;`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;
   `source_majorOpeners major`;`source_majorLevels major`;`source_majorArgs major`;`source_majorCtors major`;
   `source_majorNfs major`]SOURCE_TARGET_MAJOR_NFS_MEMBER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `e:source_nest_ctor_nf`) THEN REWRITE_TAC[]);;
let SOURCE_GENERATED_CLASS_CTOR_MEMBER = prove
 (`!ms r env p tys tbl out major name e.
   source_classesNfs r env p tys tbl ms=INR out /\ MEM major out ==>
   (MEM e(FILTER(\nf. source_nfCtor nf=name)(source_majorNfs major)) <=>
    source_nfCtor e=name /\ MEM e tbl /\
    EX(\c. cv_name(FST c)=source_nfCtor e)(source_majorCtors major) /\
    source_targetClassMatch r env p tys(source_majorOpeners major)(source_majorLevels major)
     (source_majorArgs major)(source_nfLevels e)(source_nfArgs e)=INR T)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[MEM_FILTER] THEN
  MP_TAC(SPECL[`ms:source_target_major list`;`r:source_calls`;`env:kenv`;`p:source_block_shape`;
   `tys:kexpr list`;`tbl:source_nest_ctor_nf list`;`out:source_target_major list`;`major:source_target_major`;
   `e:source_nest_ctor_nf`]SOURCE_GENERATED_CLASS_NF_MEMBER) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;
let source_generated_class_filter_theorems=[
 "SOURCE_CLASSES_NFS_FILTER_RUNS",SOURCE_CLASSES_NFS_FILTER_RUNS;
 "SOURCE_GENERATED_CLASS_NF_MEMBER",SOURCE_GENERATED_CLASS_NF_MEMBER;
 "SOURCE_GENERATED_CLASS_CTOR_MEMBER",SOURCE_GENERATED_CLASS_CTOR_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED CLASS FILTER VERIFIED] %s\n%!" name)source_generated_class_filter_theorems;;
