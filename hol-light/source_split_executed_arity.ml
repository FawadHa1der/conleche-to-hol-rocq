(* The normalization run stays in its original environment; K53 and
   class generation may execute after constructors have been installed. *)
open Con_leche;;
open Source_nf_opened_arity;;
open Source_k53_leaf_arity;;
open Source_class_generated_k53;;
let SOURCE_SPLIT_CLASS_EXECUTED_INDEX_COUNT = prove
 (`!nf r env genEnv ctx fuel prog hi crest st ks nds body st' fv caps ps fs s cs us0 ds0 ctor
     p tys rd ms c out j t k b ys result.
   let a=source_bs_nP p+source_blockK p in
   let mc=source_getDefault ms t source_defaultMajor in
   let entry=source_nestCtorNf ctx prog hi us0 ds0 ctor nds body in
   source_ctxFind ctx=Env_find env /\ source_ctxNames ctx=source_memberNames p /\
   Env_find env(source_majorInd mc)=SOME(CIIndAll fv caps) /\
   cv_type fv=source_mkPis ps(source_mkPis fs(ESort s)) /\
   source_nestContainer ctx(source_majorInd mc)=SOME(LENGTH(ps:kexpr list),cs) /\
   source_majorNumParams mc=LENGTH(ps:kexpr list) /\ source_majorNumIndices mc=LENGTH(fs:kexpr list) /\
   LENGTH(source_majorArgs mc)=LENGTH(ps:kexpr list) /\ source_hiAt ctx(LENGTH prog)<=hi /\
   source_nestFields(source_nestPos r env ctx fuel)prog hi nf 0 crest st=INR(ks,(nds,(body,st'))) /\
   source_classCtorOf r genEnv p tys rd ms c(ctor,nf)=INR out /\
   source_nthOption(source_ctorKinds out)j=SOME(SourceFieldRecursive t k) /\
   MEM entry(FILTER(\e. source_nfCtor e=cv_name ctor)(source_majorNfs(source_getDefault ms c source_defaultMajor))) /\
   source_openPisAtFvars(source_ctorNumFields out)(source_ctorDeclared out)b=SOME(ys,result) /\
   source_fvarRange(source_ctorWalked out)<=a /\ source_fvarRange(source_nfType entry)<=a /\
   LENGTH(source_majorOpeners mc)<=a ==>
   ?ws tele leaf usM.
    source_targetPiDomsWith ys(source_ctorWalked out)=SOME ws /\
    source_stripPis k(source_getDefault ws j(EBVar 0))=SOME(tele,leaf) /\
    getAppFn leaf=EConst(source_majorInd mc)usM /\
    LENGTH(source_drop(source_majorNumParams mc)(getAppArgs leaf))=source_majorNumIndices mc`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctorNumFields(out:source_class_ctor)=nf` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`genEnv:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
      `ms:source_target_major list`;`c:num`;`(ctor:constant_val,nf:num)`;`out:source_class_ctor`]SOURCE_CLASS_CTOR_FIELDS) THEN
    ASM_REWRITE_TAC[FST;SND] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`genEnv:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
    `ms:source_target_major list`;`c:num`;`(ctor:constant_val,nf:num)`;`out:source_class_ctor`;`j:num`;`t:num`;`k:num`;
    `source_nestCtorNf ctx prog hi us0 ds0 ctor nds body`;`b:num`;`ys:kexpr list`;`result:kexpr`]SOURCE_CLASS_GENERATED_K53) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;FST;SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `ws:kexpr list`(X_CHOOSE_THEN `tele:kexpr list`(X_CHOOSE_THEN `leaf:kexpr`
   (X_CHOOSE_THEN `usM:klevel list`(X_CHOOSE_THEN `us:klevel list`(X_CHOOSE_THEN `params:kexpr list`
    (X_CHOOSE_THEN `es:kexpr list`(X_CHOOSE_THEN `field:kexpr` STRIP_ASSUME_TAC)))))))) THEN
  SUBGOAL_THEN `ALL(source_fieldLeafArity(source_ctxNames ctx)
    (source_majorInd(source_getDefault ms t source_defaultMajor))(LENGTH(ps:kexpr list)+LENGTH(fs:kexpr list)))es` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL[`nf:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`fuel:num`;
     `prog:source_nest_hole list`;`hi:num`;`crest:kexpr`;`st:source_nest_state`;
     `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`;
     `source_majorInd(source_getDefault ms t source_defaultMajor)`;`fv:constant_val`;`caps:ind_caps`;
     `ps:kexpr list`;`fs:kexpr list`;`s:klevel`;`cs:(constant_val#num)list`;`us0:klevel list`;`ds0:kexpr list`;
     `ctor:constant_val`;`source_ctorDeclared out`;`b:num`;`ys:kexpr list`;`result:kexpr`;`es:kexpr list`]
      SOURCE_EXECUTED_NF_OPENED_ARITY) THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_fieldLeafArity(source_memberNames p)
    (source_majorInd(source_getDefault ms t source_defaultMajor))(LENGTH(ps:kexpr list)+LENGTH(fs:kexpr list))field` ASSUME_TAC THENL
   [SUBGOAL_THEN `MEM(field:kexpr)es` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ASM_MESON_TAC[ALL_MEM]];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(params:kexpr list)=LENGTH(ps:kexpr list)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`genEnv:kenv`;`p:source_block_shape`;`tys:kexpr list`;
      `source_majorOpeners(source_getDefault ms t source_defaultMajor)`;
      `source_majorLevels(source_getDefault ms t source_defaultMajor)`;
      `source_majorArgs(source_getDefault ms t source_defaultMajor)`;`us:klevel list`;`params:kexpr list`]
      SOURCE_TARGET_CLASS_MATCH_LEVELS) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`ws:kexpr list`;`tele:kexpr list`;`leaf:kexpr`;`usM:klevel list`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_K53_FIELD_INDEX_COUNT THEN
  MAP_EVERY EXISTS_TAC[`field:kexpr`;`tele:kexpr list`;`source_memberNames p`;
   `source_majorInd(source_getDefault ms t source_defaultMajor)`;`us:klevel list`;`params:kexpr list`;`LENGTH(ps:kexpr list)`] THEN
  ASM_MESON_TAC[]);;
let source_split_executed_arity_theorems=["SOURCE_SPLIT_CLASS_EXECUTED_INDEX_COUNT",SOURCE_SPLIT_CLASS_EXECUTED_INDEX_COUNT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SPLIT EXECUTED ARITY VERIFIED] %s\n%!" name)source_split_executed_arity_theorems;;
