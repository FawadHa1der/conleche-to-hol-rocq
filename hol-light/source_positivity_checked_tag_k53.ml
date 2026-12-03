(* Keep the actual caller tag when selecting the PosDeriv record checked
   by the generated recursive-field classifier. The executed comparison is
   extracted from the occurrence relation, separately from compatibility. *)
open Con_leche;;
open Source_positivity_generated_k53_entry;;
open Source_checked_class_tag;;
let SOURCE_POS_CHECKED_TAG_K53 = prove
 (`!r normalEnv env ctx tbl roots u cs cv nf crest ks nds body ts p tys classes generated major rd c out j t tele S count data levels params member majors D phi frame m idx value tagged.
   source_posTreeRecords r normalEnv ctx tbl roots /\ MEM u(source_posForest roots) /\
   source_posNodeFrame r normalEnv ctx u /\
   source_nestGroupCtors ctx(LENGTH(source_keyArgs(source_posKey u)))(MAP FST(source_posGroup u))=INR cs /\ MEM(cv,nf)cs /\
   source_nestCrest(MAP FST(source_posGroup u))(source_keyLevels(source_posKey u))(source_keyArgs(source_posKey u))
    (source_mapIdx(\i p. EFVar(source_hiAt ctx(LENGTH(source_posAnc u))+i)(SND p))(source_posGroup u))
    (source_instantiateLevels(cv_lparams cv)(source_keyLevels(source_posKey u))(cv_type cv))=SOME crest /\
   source_posDeriv r normalEnv ctx
    (SourcePosTele(source_posGroupStack ctx(source_posAnc u)(source_keyLevels(source_posKey u))
      (source_keyArgs(source_posKey u))(source_posGroup u))
     (source_hiAt ctx(LENGTH(source_posAnc u))+LENGTH(source_posGroup u))nf 0 crest ks nds body)ts /\
   source_classesNfs r env p tys tbl classes=INR generated /\ MEM major generated /\
   MEM(cv,nf)(source_majorCtors major) /\
   SetTheory S /\
   source_checkedClassTag S count data levels params member r env p tys ctx(source_posAnc u)
    (source_keyLevels(source_posKey u))(source_keyArgs(source_posKey u))majors D phi frame m idx value tagged /\
   major=majors(source_graphCallerTag S tagged) /\
   major=source_getDefault generated c source_defaultMajor /\
   source_classCtorOf r env p tys rd generated c(cv,nf)=INR out /\
   source_nthOption(source_ctorKinds out)j=SOME(SourceFieldRecursive t tele) ==>
   ?fvs tail doms leaf ds f.
    source_openPisAtFvars(source_ctorNumFields out)(source_ctorWalked out)(source_bs_nP p+source_blockK p)=SOME(fvs,tail) /\
    source_stripPis tele(source_fvarTypeD(source_getDefault fvs j(EBVar 0)))=SOME(doms,leaf) /\
    source_classLeafAt(source_getDefault generated t source_defaultMajor)leaf /\
    source_targetPiDomsWith fvs(source_nfType
     (source_nestCtorNf ctx(source_posGroupStack ctx(source_posAnc u)(source_keyLevels(source_posKey u))
      (source_keyArgs(source_posKey u))(source_posGroup u))
      (source_hiAt ctx(LENGTH(source_posAnc u))+LENGTH(source_posGroup u))
      (source_keyLevels(source_posKey u))(source_keyArgs(source_posKey u))cv nds body))=SOME ds /\
    source_nthOption ds j=SOME f /\
    source_targetK53 r env p tys(source_getDefault generated t source_defaultMajor)doms leaf f=INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_targetClassMatch r env p tys(source_majorOpeners major)(source_majorLevels major)
    (source_majorArgs major)(source_keyLevels(source_posKey u))
    (MAP(source_replaceFVars(source_nestHoleImg ctx(source_posAnc u)))(source_keyArgs(source_posKey u)))=INR T` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`count:num`;`data:num->source_lfp_datum`;`levels:num->kname->num`;
     `params:num->num->V`;`member:num->num`;`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;
     `ctx:source_nest_ctx`;`source_posAnc u`;`source_keyLevels(source_posKey u)`;`source_keyArgs(source_posKey u)`;
     `majors:num->source_target_major`;`D:source_lfp_datum`;`phi:kname->num`;`frame:num->V`;`m:num`;
     `idx:V`;`value:V`;`tagged:V`]SOURCE_CHECKED_CLASS_TAG_INDEX) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     DISCH_THEN(CONJUNCTS_THEN2(K ALL_TAC)(CONJUNCTS_THEN2 MP_TAC(K ALL_TAC))) THEN
     REWRITE_TAC[GSYM(ASSUME `(major:source_target_major)=majors(source_graphCallerTag S tagged)`)] THEN DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`normalEnv:kenv`;`env:kenv`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
    `roots:source_pos_tree list`;`u:source_pos_tree`;`cs:(constant_val#num)list`;`cv:constant_val`;`nf:num`;
    `crest:kexpr`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`ts:source_pos_tree list`;
    `p:source_block_shape`;`tys:kexpr list`;`classes:source_target_major list`;`generated:source_target_major list`;
    `major:source_target_major`;`rd:source_class_read`;`c:num`;`out:source_class_ctor`;`j:num`;`t:num`;`tele:num`]
    SOURCE_POS_GENERATED_NODE_K53) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let source_positivity_checked_tag_k53_theorems=["SOURCE_POS_CHECKED_TAG_K53",SOURCE_POS_CHECKED_TAG_K53];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY CHECKED TAG K53 VERIFIED] %s\n%!" name)source_positivity_checked_tag_k53_theorems;;
