(* Accepted normalization fixes the index arity before any recursive
   argument value is chosen, including empty argument domains. *)
open Con_leche;;
open Source_accepted_sequential_call;;
let SOURCE_RECORDED_CALL_INDEX_ARITY = prove
 (`!g c x fvs res ws env l vs indices D m cv caps r fe p isRec pass tys ca entry cs.
   let q=source_getDefault(source_ihRows x)l(0,(0,0)) in
   let t=FST(SND q) in
   source_consBlockCtors(source_bs_nP(source_passShape pass))(source_passCtors pass)(source_flattenEnv(source_passEnv pass))=env /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_checkBlockPass r fe p isRec=INR pass /\
   source_classesNfs r env(source_passShape pass)tys(source_passTable pass)(source_passClasses pass)=INR(source_genClasses g) /\
   MEM ca(source_majorCtors(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   MEM entry(FILTER(\e. source_nfCtor e=cv_name(FST ca))(source_majorNfs(source_getDefault(source_genClasses g)c source_defaultMajor))) /\
   source_classCtorOf r env(source_passShape pass)tys(source_passReading pass)(source_genClasses g)c ca=INR x /\
   source_nthOption(source_ctorKinds x)(FST q)=SOME(SourceFieldRecursive t(SND(SND q))) /\
   source_fvarRange(source_ctorWalked x)<=source_bs_nP(source_passShape pass)+source_blockK(source_passShape pass) /\
   source_fvarRange(source_nfType entry)<=source_bs_nP(source_passShape pass)+source_blockK(source_passShape pass) /\
   LENGTH(source_majorOpeners(source_getDefault(source_genClasses g)t source_defaultMajor))<=source_bs_nP(source_passShape pass)+source_blockK(source_passShape pass) /\
   source_targetCtorsOf(source_flattenEnv(source_passEnv pass))(source_majorInd(source_getDefault(source_genClasses g)t source_defaultMajor))=SOME(LENGTH(source_lfpParams D),cs) /\
   source_majorNumParams(source_getDefault(source_genClasses g)t source_defaultMajor)=LENGTH(source_lfpParams D) /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
   source_ihParts g t(SND(SND q))(source_getDefault ws(FST q)(EBVar 0))(LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME(vs,indices) /\
   source_lfpFormerEntry D env m(source_majorInd(source_getDefault(source_genClasses g)t source_defaultMajor))cv caps /\
   LENGTH(source_majorArgs(source_getDefault(source_genClasses g)t source_defaultMajor))=LENGTH(source_lfpParams D) /\
   source_majorNumIndices(source_getDefault(source_genClasses g)t source_defaultMajor)=LENGTH(source_lfpIndices D m) ==>
   LENGTH indices=source_majorNumIndices(source_getDefault(source_genClasses g)t source_defaultMajor)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `cv_type cv=source_mkPis(source_lfpOwnParams D m)
    (source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv))) /\
    LENGTH(source_lfpOwnParams D m)=LENGTH(source_lfpParams D)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(indices:kexpr list)=source_majorNumIndices(source_getDefault(source_genClasses g)
    (FST(SND(source_getDefault(source_ihRows x)l(0,(0,0)))))source_defaultMajor)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`pass:source_block_pass`;`env:kenv`;
      `tys:kexpr list`;`source_genClasses g`;`c:num`;`ca:constant_val#num`;`entry:source_nest_ctor_nf`;`x:source_class_ctor`;
      `FST(source_getDefault(source_ihRows x)l(0,(0,0)))`;
      `FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`;
      `SND(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`;
      `LENGTH(source_genPrefix g)`;`fvs:kexpr list`;`res:kexpr`;`ws:kexpr list`;`cv:constant_val`;`caps:ind_caps`;
      `source_lfpOwnParams D m`;`source_lfpIndices D m`;`source_formerSort cv`;`cs:(constant_val#num)list`;
      `g:source_class_gen`;`LENGTH(source_genPrefix g)+source_ctorNumFields x`;`vs:kexpr list`;`indices:kexpr list`]
      SOURCE_SPLIT_PASS_RECURSIVE_IH_INDEX_COUNT) THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC SOURCE_BLOCK_CTORS_INDUCTIVE_REFLECT THEN
    MAP_EVERY EXISTS_TAC[`source_passCtors pass`;`source_bs_nP(source_passShape pass)`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;
let source_recorded_call_arity_theorems=["SOURCE_RECORDED_CALL_INDEX_ARITY",SOURCE_RECORDED_CALL_INDEX_ARITY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORDED CALL ARITY VERIFIED] %s\n%!" name)source_recorded_call_arity_theorems;;
