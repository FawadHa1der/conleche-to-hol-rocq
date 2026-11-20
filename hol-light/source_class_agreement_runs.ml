(* The actual constructor classification retains successful recursive
   field agreement at each selected field, and its original opening. *)
open Con_leche;;
open Source_class_fields;;
open Source_projection_run;;
let SOURCE_CLASS_FIELDS_AGREE_UNIT = prove
 (`!ks r env p tys ms fvs es i out.
   source_classFieldsAgree r env p tys ms fvs es i ks=INR out ==> out=T`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_CLASS_FIELDS_AGREE;injectivity "sum"] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `h:source_class_field`(cases "source_class_field")) THEN
  REWRITE_TAC[SOURCE_CLASS_FIELDS_AGREE;SOURCE_BIND_SUCCESS] THEN ASM_MESON_TAC[]);;
let SOURCE_CLASS_FIELDS_AGREE_ENTRY = prove
 (`!ks r env p tys ms fvs es i j t tele.
   source_classFieldsAgree r env p tys ms fvs es i ks=INR T /\
   source_nthOption ks j=SOME(SourceFieldRecursive t tele) ==>
   ?doms leaf. source_stripPis tele(source_fvarTypeD(source_getDefault fvs(i+j)(EBVar 0)))=SOME(doms,leaf) /\
    source_classLeafAt(source_getDefault ms t source_defaultMajor)leaf /\
    source_classNodesAgree r env p tys(source_getDefault ms t source_defaultMajor)doms leaf fvs(i+j)es=INR T`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_NTH_OPTION;LENGTH;LT;distinctness "option"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `h:source_class_field`(cases "source_class_field")) THEN
  STRUCT_CASES_TAC(ISPEC `j:num` num_CASES) THEN
  REWRITE_TAC[SOURCE_CLASS_FIELDS_AGREE;SOURCE_NTH_OPTION_CONS;NOT_SUC;SUC_SUB1;ADD_CLAUSES;
    distinctness "source_class_field";injectivity "option";injectivity "source_class_field";
    SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN] THEN
  REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;
      `ms:source_target_major list`;`fvs:kexpr list`;`es:source_nest_ctor_nf list`;`SUC i`;`n:num`;`t':num`;`tele:num`]) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES];
    MAP_EVERY EXISTS_TAC[`FST(x:kexpr list#kexpr)`;`SND(x:kexpr list#kexpr)`] THEN
    ASM_MESON_TAC[PAIR;SOURCE_CLASS_NODES_UNIT];
    FIRST_X_ASSUM(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;
      `ms:source_target_major list`;`fvs:kexpr list`;`es:source_nest_ctor_nf list`;`SUC i`;`n:num`;`t':num`;`tele:num`]) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES]]);;
let SOURCE_CLASS_CTOR_AGREEMENT_RUN = prove
 (`!r env p tys rd ms c ca out.
   source_classCtorOf r env p tys rd ms c ca=INR out ==>
   ?fvs tail.
    source_openPisAtFvars(source_ctorNumFields out)(source_ctorWalked out)(source_bs_nP p+source_blockK p)=SOME(fvs,tail) /\
    source_classFieldsAgree r env p tys ms fvs
     (FILTER(\e. source_nfCtor e=cv_name(FST ca))(source_majorNfs(source_getDefault ms c source_defaultMajor)))
     0(source_ctorKinds out)=INR T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_CTOR_OF;LET_DEF;LET_END_DEF;
    SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[SOURCE_CTORNUMFIELDS;SOURCE_CTORWALKED;SOURCE_CTORKINDS] THEN
  MAP_EVERY EXISTS_TAC[`FST(x'':kexpr list#kexpr)`;`SND(x'':kexpr list#kexpr)`] THEN
  ASM_REWRITE_TAC[PAIR] THEN
  ASM_MESON_TAC[SOURCE_CLASS_FIELDS_AGREE_UNIT]);;
let source_class_agreement_runs_theorems=[
 "SOURCE_CLASS_FIELDS_AGREE_UNIT",SOURCE_CLASS_FIELDS_AGREE_UNIT;
 "SOURCE_CLASS_FIELDS_AGREE_ENTRY",SOURCE_CLASS_FIELDS_AGREE_ENTRY;
 "SOURCE_CLASS_CTOR_AGREEMENT_RUN",SOURCE_CLASS_CTOR_AGREEMENT_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS AGREEMENT RUNS VERIFIED] %s\n%!" name)source_class_agreement_runs_theorems;;
