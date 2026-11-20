(* End-to-end K53 correspondence from the actual constructor-classifier
   execution to the selected field at the actual generated rule opening. *)
open Con_leche;;
open Source_class_k53_entry;;
open Source_generated_k53_rename;;
let SOURCE_CLASS_GENERATED_K53 = prove
 (`!r env p tys rd ms c ca out j t k e b ys result.
   let a=source_bs_nP p+source_blockK p in
   let mc=source_getDefault ms t source_defaultMajor in
   source_classCtorOf r env p tys rd ms c ca=INR out /\
   source_nthOption(source_ctorKinds out)j=SOME(SourceFieldRecursive t k) /\
   MEM e(FILTER(\e. source_nfCtor e=cv_name(FST ca))(source_majorNfs(source_getDefault ms c source_defaultMajor))) /\
   source_openPisAtFvars(source_ctorNumFields out)(source_ctorDeclared out)b=SOME(ys,result) /\
   source_fvarRange(source_ctorWalked out)<=a /\ source_fvarRange(source_nfType e)<=a /\
   LENGTH(source_majorOpeners mc)<=a ==>
   ?ws teleR leafR usM us params es fieldR.
    source_targetPiDomsWith ys(source_ctorWalked out)=SOME ws /\
    source_stripPis k(source_getDefault ws j(EBVar 0))=SOME(teleR,leafR) /\
    getAppFn leafR=EConst(source_majorInd mc)usM /\
    source_targetPiDomsWith ys(source_nfType e)=SOME es /\ source_nthOption es j=SOME fieldR /\
    source_eraseFVarTys fieldR=source_eraseFVarTys(source_mkPis teleR
     (mkAppN(EConst(source_majorInd mc)us)(APPEND params(source_drop(source_majorNumParams mc)(getAppArgs leafR))))) /\
    source_nestOcc(source_memberNames p)0 0(mkAppN(EConst(source_majorInd mc)us)params) /\
    source_targetClassMatch r env p tys(source_majorOpeners mc)(source_majorLevels mc)(source_majorArgs mc)us params=INR T /\
    ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=LENGTH(source_majorOpeners mc))params`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
    `ms:source_target_major list`;`c:num`;`ca:constant_val#num`;`out:source_class_ctor`;`j:num`;`t:num`;`k:num`;
    `e:source_nest_ctor_nf`]SOURCE_CLASS_CTOR_K53_ENTRY) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `xs:kexpr list`(X_CHOOSE_THEN `tail:kexpr`(X_CHOOSE_THEN `tele:kexpr list`
    (X_CHOOSE_THEN `leaf:kexpr`(X_CHOOSE_THEN `ds:kexpr list`(X_CHOOSE_THEN `field:kexpr` STRIP_ASSUME_TAC)))))) THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;
    `source_getDefault ms t source_defaultMajor`;`source_ctorNumFields out`;`source_ctorWalked out`;
    `source_bs_nP p+source_blockK p`;`xs:kexpr list`;`tail:kexpr`;`source_ctorDeclared out`;`b:num`;
    `ys:kexpr list`;`result:kexpr`;`source_nfType e`;`ds:kexpr list`;`j:num`;`k:num`;
    `tele:kexpr list`;`leaf:kexpr`;`field:kexpr`]SOURCE_GENERATED_K53_RENAME) THEN ASM_REWRITE_TAC[]);;
let source_class_generated_k53_theorems=["SOURCE_CLASS_GENERATED_K53",SOURCE_CLASS_GENERATED_K53];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS GENERATED K53 VERIFIED] %s\n%!" name)source_class_generated_k53_theorems;;
