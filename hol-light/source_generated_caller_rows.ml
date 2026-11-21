(* Select the exact normalized record and recursive field from the actual
   constructor-classification output consumed by the generated minor. *)
open Con_leche;;
open Source_generated_recursive_ready;;
let SOURCE_CLASS_CTOR_NORMAL_ENTRY = prove
 (`!r env p tys rd ms c ca x.
   source_classCtorOf r env p tys rd ms c ca=INR x ==>
   ?entry. MEM entry(FILTER(\e. source_nfCtor e=cv_name(FST ca))
    (source_majorNfs(source_getDefault ms c source_defaultMajor))) /\
    source_ctorWalked x=source_nfType entry`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_CTOR_OF;LET_DEF;LET_END_DEF;
    SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[SOURCE_CTORWALKED] THEN
  FIRST_X_ASSUM(fun th ->
    let l,r=dest_eq(concl th) in
    let f,args=strip_comb l in
    if fst(dest_const f)="source_nthOption" && type_of(rand r)=`:source_nest_ctor_nf` then
      EXISTS_TAC(rand r) THEN REWRITE_TAC[] THEN
      MP_TAC(REWRITE_RULE[SOURCE_NTH_OPTION_RUN]th) THEN MESON_TAC[MEM_EL]
    else failwith "selected normal entry"));;
let SOURCE_CLASS_CTOR_RECURSIVE_ROW = prove
 (`!r env p tys rd ms c ca x l.
   source_classCtorOf r env p tys rd ms c ca=INR x /\ l<LENGTH(source_ihRows x) ==>
   source_nthOption(source_ctorKinds x)(FST(source_getDefault(source_ihRows x)l(0,(0,0))))=
    SOME(SourceFieldRecursive(FST(SND(source_getDefault(source_ihRows x)l(0,(0,0)))))
     (SND(SND(source_getDefault(source_ihRows x)l(0,(0,0))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM(source_getDefault(source_ihRows x)l(0,(0,0)))(source_ihRows x)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_GET_DEFAULT] THEN ASM_MESON_TAC[MEM_EL];ALL_TAC] THEN
  MP_TAC(SPECL[`x:source_class_ctor`;`FST(source_getDefault(source_ihRows x)l(0,(0,0)))`;
    `FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`;
    `SND(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`]SOURCE_IH_ROWS_MEMBER) THEN
  ASM_REWRITE_TAC[PAIR] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(source_ctorKinds x)=source_ctorNumFields x` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLASS_CTOR_FIELDS];ALL_TAC] THEN
  SUBGOAL_THEN `FST(source_getDefault(source_ihRows x)l(0,(0,0)))<LENGTH(source_ctorKinds x)` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_NTH_OPTION] THEN ASM_MESON_TAC[SOURCE_GET_DEFAULT]);;
let SOURCE_READY_CALLER_NORMAL_RANGE = prove
 (`!r env p tys rd g c ca x.
   source_classCtorOf r env p tys rd(source_genClasses g)c ca=INR x /\
   source_generationReady g /\ source_genNumParams g=source_bs_nP p /\
   MEM x(source_getDefault(source_genCtors g)c []) ==>
   ?entry. MEM entry(FILTER(\e. source_nfCtor e=cv_name(FST ca))
    (source_majorNfs(source_getDefault(source_genClasses g)c source_defaultMajor))) /\
    source_ctorWalked x=source_nfType entry /\
    source_fvarRange(source_ctorWalked x)<=source_bs_nP p+source_blockK p /\
    source_fvarRange(source_nfType entry)<=source_bs_nP p+source_blockK p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
    `source_genClasses g`;`c:num`;`ca:constant_val#num`;`x:source_class_ctor`]SOURCE_CLASS_CTOR_NORMAL_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `entry:source_nest_ctor_nf` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`source_blockK p`]SOURCE_READY_CTOR_RANGES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EXISTS_TAC `entry:source_nest_ctor_nf` THEN ASM_REWRITE_TAC[]);;
let source_generated_caller_rows_theorems=[
 "SOURCE_CLASS_CTOR_NORMAL_ENTRY",SOURCE_CLASS_CTOR_NORMAL_ENTRY;
 "SOURCE_CLASS_CTOR_RECURSIVE_ROW",SOURCE_CLASS_CTOR_RECURSIVE_ROW;
 "SOURCE_READY_CALLER_NORMAL_RANGE",SOURCE_READY_CALLER_NORMAL_RANGE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED CALLER ROWS VERIFIED] %s\n%!" name)source_generated_caller_rows_theorems;;
