(* The original accepted normalization trace determines recursive arity
   for the actual later generator environment, without rerunning the walk. *)
open Con_leche;;
open Source_split_ctor_trace;;
open Source_split_executed_arity;;
open Source_ih_index_count;;
let SOURCE_SPLIT_PASS_RECURSIVE_LEAF_ARITY = prove
 (`!r fe p isRec q genEnv tys ms c ca entry out j t k b ys result ws fv caps ps fs s cs.
   let env=source_flattenEnv(source_passEnv q) in
   let a=source_bs_nP(source_passShape q)+source_blockK(source_passShape q) in
   let mc=source_getDefault ms t source_defaultMajor in
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_checkBlockPass r fe p isRec=INR q /\
   source_classesNfs r genEnv(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR ms /\
   MEM ca(source_majorCtors(source_getDefault ms c source_defaultMajor)) /\
   MEM entry(FILTER(\e. source_nfCtor e=cv_name(FST ca))(source_majorNfs(source_getDefault ms c source_defaultMajor))) /\
   source_classCtorOf r genEnv(source_passShape q)tys(source_passReading q)ms c ca=INR out /\
   source_nthOption(source_ctorKinds out)j=SOME(SourceFieldRecursive t k) /\
   source_openPisAtFvars(source_ctorNumFields out)(source_ctorDeclared out)b=SOME(ys,result) /\
   source_targetPiDomsWith ys(source_ctorWalked out)=SOME ws /\
   source_fvarRange(source_ctorWalked out)<=a /\ source_fvarRange(source_nfType entry)<=a /\
   LENGTH(source_majorOpeners mc)<=a /\
   Env_find env(source_majorInd mc)=SOME(CIIndAll fv caps) /\
   cv_type fv=source_mkPis ps(source_mkPis fs(ESort s)) /\
   source_targetCtorsOf env(source_majorInd mc)=SOME(LENGTH(ps:kexpr list),cs) /\
   source_majorNumParams mc=LENGTH(ps:kexpr list) /\ source_majorNumIndices mc=LENGTH(fs:kexpr list) /\
   LENGTH(source_majorArgs mc)=LENGTH(ps:kexpr list) ==>
   ?tele leaf usM.
    source_stripPis k(source_getDefault ws j(EBVar 0))=SOME(tele,leaf) /\
    getAppFn leaf=EConst(source_majorInd mc)usM /\
    LENGTH(source_drop(source_majorNumParams mc)(getAppArgs leaf))=source_majorNumIndices mc`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `genEnv:kenv`;`tys:kexpr list`;`ms:source_target_major list`;`c:num`;`ca:constant_val#num`;`entry:source_nest_ctor_nf`]
    SOURCE_BLOCK_PASS_SPLIT_CTOR_TRACE) THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `source_nestContainer ctx(source_majorInd(source_getDefault ms t source_defaultMajor))=
    SOME(LENGTH(ps:kexpr list),cs)` ASSUME_TAC THENL
   [UNDISCH_TAC `source_targetCtorsOf(source_flattenEnv(source_passEnv q))
      (source_majorInd(source_getDefault ms t source_defaultMajor))=SOME(LENGTH(ps:kexpr list),cs)` THEN
    ASM_REWRITE_TAC[SOURCE_TARGET_CTORS_OF;SOURCE_NEST_CONTAINER;SOURCE_CTXFIND];ALL_TAC] THEN
  MP_TAC(SPECL[`SND(ca:constant_val#num)`;`r:source_calls`;`source_flattenEnv(source_passEnv q)`;`genEnv:kenv`;`ctx:source_nest_ctx`;
    `fuel:num`;`prog:source_nest_hole list`;`hi:num`;`crest:kexpr`;`st:source_nest_state`;
    `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`;
    `fv:constant_val`;`caps:ind_caps`;`ps:kexpr list`;`fs:kexpr list`;`s:klevel`;`cs:(constant_val#num)list`;
    `us:klevel list`;`ds:kexpr list`;`FST(ca:constant_val#num)`;`source_passShape q`;
    `tys:kexpr list`;`source_passReading q`;`ms:source_target_major list`;`c:num`;`out:source_class_ctor`;
    `j:num`;`t:num`;`k:num`;`b:num`;`ys:kexpr list`;`result:kexpr`]SOURCE_SPLIT_CLASS_EXECUTED_INDEX_COUNT) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;PAIR;LE_REFL] THEN
  ANTS_TAC THENL
   [ONCE_REWRITE_TAC[GSYM(ASSUME `entry=source_nestCtorNf ctx prog hi us ds(FST(ca:constant_val#num))nds body`)] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ws':kexpr list`(X_CHOOSE_THEN `tele:kexpr list`
    (X_CHOOSE_THEN `leaf:kexpr`(X_CHOOSE_THEN `usM:klevel list` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `ws':kexpr list=ws` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`tele:kexpr list`;`leaf:kexpr`;`usM:klevel list`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_SPLIT_PASS_RECURSIVE_IH_INDEX_COUNT = prove
 (`!r fe p isRec q genEnv tys ms c ca entry out j t k b ys result ws fv caps ps fs s cs g d vs indices.
   let env=source_flattenEnv(source_passEnv q) in
   let a=source_bs_nP(source_passShape q)+source_blockK(source_passShape q) in
   let mc=source_getDefault ms t source_defaultMajor in
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_checkBlockPass r fe p isRec=INR q /\
   source_classesNfs r genEnv(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR ms /\
   MEM ca(source_majorCtors(source_getDefault ms c source_defaultMajor)) /\
   MEM entry(FILTER(\e. source_nfCtor e=cv_name(FST ca))(source_majorNfs(source_getDefault ms c source_defaultMajor))) /\
   source_classCtorOf r genEnv(source_passShape q)tys(source_passReading q)ms c ca=INR out /\
   source_nthOption(source_ctorKinds out)j=SOME(SourceFieldRecursive t k) /\
   source_openPisAtFvars(source_ctorNumFields out)(source_ctorDeclared out)b=SOME(ys,result) /\
   source_targetPiDomsWith ys(source_ctorWalked out)=SOME ws /\
   source_fvarRange(source_ctorWalked out)<=a /\ source_fvarRange(source_nfType entry)<=a /\
   LENGTH(source_majorOpeners mc)<=a /\
   Env_find env(source_majorInd mc)=SOME(CIIndAll fv caps) /\
   cv_type fv=source_mkPis ps(source_mkPis fs(ESort s)) /\
   source_targetCtorsOf env(source_majorInd mc)=SOME(LENGTH(ps:kexpr list),cs) /\
   source_majorNumParams mc=LENGTH(ps:kexpr list) /\ source_majorNumIndices mc=LENGTH(fs:kexpr list) /\
   LENGTH(source_majorArgs mc)=LENGTH(ps:kexpr list) /\
   source_genClasses g=ms /\ source_ihParts g t k(source_getDefault ws j(EBVar 0))d=SOME(vs,indices) ==>
   LENGTH indices=source_majorNumIndices mc`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `genEnv:kenv`;`tys:kexpr list`;`ms:source_target_major list`;`c:num`;`ca:constant_val#num`;`entry:source_nest_ctor_nf`;
    `out:source_class_ctor`;`j:num`;`t:num`;`k:num`;`b:num`;`ys:kexpr list`;`result:kexpr`;`ws:kexpr list`;
    `fv:constant_val`;`caps:ind_caps`;`ps:kexpr list`;`fs:kexpr list`;`s:klevel`;`cs:(constant_val#num)list`]
    SOURCE_SPLIT_PASS_RECURSIVE_LEAF_ARITY) THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(X_CHOOSE_THEN `tele:kexpr list`(X_CHOOSE_THEN `leaf:kexpr`(X_CHOOSE_THEN `usM:klevel list` STRIP_ASSUME_TAC))) THEN
  MATCH_MP_TAC SOURCE_IH_PARTS_INDEX_COUNT THEN
  MAP_EVERY EXISTS_TAC[`g:source_class_gen`;`t:num`;`k:num`;`source_getDefault ws j(EBVar 0)`;
    `tele:kexpr list`;`leaf:kexpr`;`source_majorInd(source_getDefault ms t source_defaultMajor)`;
    `usM:klevel list`;`d:num`;`vs:kexpr list`] THEN ASM_REWRITE_TAC[]);;
let source_split_pass_arity_theorems=[
 "SOURCE_SPLIT_PASS_RECURSIVE_LEAF_ARITY",SOURCE_SPLIT_PASS_RECURSIVE_LEAF_ARITY;
 "SOURCE_SPLIT_PASS_RECURSIVE_IH_INDEX_COUNT",SOURCE_SPLIT_PASS_RECURSIVE_IH_INDEX_COUNT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SPLIT PASS ARITY VERIFIED] %s\n%!" name)source_split_pass_arity_theorems;;
