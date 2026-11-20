(* Recover the precise recorded node and recursive field checked by the
   actual constructor-classification execution. *)
open Con_leche;;
open Source_class_agreement_runs;;
open Source_target_k53_shape;;
let SOURCE_CLASS_NODES_ENTRY = prove
 (`!es r env p tys mc tele leaf fvs i e.
   source_classNodesAgree r env p tys mc tele leaf fvs i es=INR T /\ MEM e es ==>
   ?ds f. source_targetPiDomsWith fvs(source_nfType e)=SOME ds /\
    source_nthOption ds i=SOME f /\ source_targetK53 r env p tys mc tele leaf f=INR T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_NODES_RUN;GSYM ALL_MEM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:source_nest_ctor_nf`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:kexpr` STRIP_ASSUME_TAC) THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `ds:kexpr list` ASSUME_TAC)
    (ISPEC `source_targetPiDomsWith fvs(source_nfType e)`(cases "option")) THENL
   [UNDISCH_TAC `source_nthOption(match source_targetPiDomsWith fvs(source_nfType e) with SOME xs -> xs | NONE -> [])i=SOME f` THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION;LENGTH;LT;distinctness "option"];
    UNDISCH_TAC `source_nthOption(match source_targetPiDomsWith fvs(source_nfType e) with SOME xs -> xs | NONE -> [])i=SOME f` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC[`ds:kexpr list`;`f:kexpr`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_CLASS_CTOR_K53_ENTRY = prove
 (`!r env p tys rd ms c ca out j t tele e.
   source_classCtorOf r env p tys rd ms c ca=INR out /\
   source_nthOption(source_ctorKinds out)j=SOME(SourceFieldRecursive t tele) /\
   MEM e(FILTER(\e. source_nfCtor e=cv_name(FST(ca:constant_val#num)))(source_majorNfs(source_getDefault ms c source_defaultMajor))) ==>
   ?fvs tail doms leaf ds f.
    source_openPisAtFvars(source_ctorNumFields out)(source_ctorWalked out)(source_bs_nP p+source_blockK p)=SOME(fvs,tail) /\
    source_stripPis tele(source_fvarTypeD(source_getDefault fvs j(EBVar 0)))=SOME(doms,leaf) /\
    source_classLeafAt(source_getDefault ms t source_defaultMajor)leaf /\
    source_targetPiDomsWith fvs(source_nfType e)=SOME ds /\ source_nthOption ds j=SOME f /\
    source_targetK53 r env p tys(source_getDefault ms t source_defaultMajor)doms leaf f=INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;
    `rd:source_class_read`;`ms:source_target_major list`;`c:num`;`ca:constant_val#num`;`out:source_class_ctor`]
    SOURCE_CLASS_CTOR_AGREEMENT_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `tail:kexpr` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL[`source_ctorKinds out`;`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;
    `ms:source_target_major list`;`fvs:kexpr list`;
    `FILTER(\e. source_nfCtor e=cv_name(FST(ca:constant_val#num)))(source_majorNfs(source_getDefault ms c source_defaultMajor))`;
    `0`;`j:num`;`t:num`;`tele:num`]SOURCE_CLASS_FIELDS_AGREE_ENTRY) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `doms:kexpr list`(X_CHOOSE_THEN `leaf:kexpr` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL[`FILTER(\e. source_nfCtor e=cv_name(FST(ca:constant_val#num)))(source_majorNfs(source_getDefault ms c source_defaultMajor))`;
    `r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;
    `source_getDefault ms t source_defaultMajor`;`doms:kexpr list`;`leaf:kexpr`;`fvs:kexpr list`;`j:num`;`e:source_nest_ctor_nf`]
    SOURCE_CLASS_NODES_ENTRY) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ds:kexpr list`(X_CHOOSE_THEN `f:kexpr` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`fvs:kexpr list`;`tail:kexpr`;`doms:kexpr list`;`leaf:kexpr`;`ds:kexpr list`;`f:kexpr`] THEN
  ASM_REWRITE_TAC[]);;
let source_class_k53_entry_theorems=[
 "SOURCE_CLASS_NODES_ENTRY",SOURCE_CLASS_NODES_ENTRY;
 "SOURCE_CLASS_CTOR_K53_ENTRY",SOURCE_CLASS_CTOR_K53_ENTRY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS K53 ENTRY VERIFIED] %s\n%!" name)source_class_k53_entry_theorems;;
