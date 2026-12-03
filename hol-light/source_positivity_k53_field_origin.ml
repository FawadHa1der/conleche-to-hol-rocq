(* The generated recursive-field check recovers the selected original
   positivity field and its exact restored syntax. Selection is derived
   from actual list positions and executed constructor field counts. *)
open Con_leche;;
open Source_positivity_generated_k53_entry;;
open Source_positivity_classified_field_erasure;;
open Source_positivity_field_origin;;
open Source_positivity_telescope_shape;;
open Source_class_fields;;
open Source_block_telescope;;
let SOURCE_POS_GENERATED_K53_FIELD_ORIGIN = prove
 (`!r normalEnv env ctx tbl roots u cs cv nf crest ks nds body ts p tys classes generated major rd c out j t tele.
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
   source_targetClassMatch r env p tys(source_majorOpeners major)(source_majorLevels major)
    (source_majorArgs major)(source_keyLevels(source_posKey u))
    (MAP(source_replaceFVars(source_nestHoleImg ctx(source_posAnc u)))(source_keyArgs(source_posKey u)))=INR T /\
   major=source_getDefault generated c source_defaultMajor /\
   source_classCtorOf r env p tys rd generated c(cv,nf)=INR out /\
   source_nthOption(source_ctorKinds out)j=SOME(SourceFieldRecursive t tele) /\
   source_rawFieldFrames(source_hiAt ctx(LENGTH(source_posAnc u))+LENGTH(source_posGroup u))nds /\
   source_frame((source_hiAt ctx(LENGTH(source_posAnc u))+LENGTH(source_posGroup u))+LENGTH(nds:kexpr list))body /\
   (!q h. source_nestHoleImg ctx(source_posGroupStack ctx(source_posAnc u)(source_keyLevels(source_posKey u))(source_keyArgs(source_posKey u))(source_posGroup u))q=SOME h ==> source_bvarBound h=0) ==>
   ?fvs tail doms leaf ds f nd.
    source_openPisAtFvars(source_ctorNumFields out)(source_ctorWalked out)(source_bs_nP p+source_blockK p)=SOME(fvs,tail) /\
    source_stripPis tele(source_fvarTypeD(source_getDefault fvs j(EBVar 0)))=SOME(doms,leaf) /\
    source_classLeafAt(source_getDefault generated t source_defaultMajor)leaf /\
    source_targetPiDomsWith fvs(source_nfType
     (source_nestCtorNf ctx(source_posGroupStack ctx(source_posAnc u)(source_keyLevels(source_posKey u))
      (source_keyArgs(source_posKey u))(source_posGroup u))
      (source_hiAt ctx(LENGTH(source_posAnc u))+LENGTH(source_posGroup u))
      (source_keyLevels(source_posKey u))(source_keyArgs(source_posKey u))cv nds body))=SOME ds /\
    source_nthOption ds j=SOME f /\
    source_targetK53 r env p tys(source_getDefault generated t source_defaultMajor)doms leaf f=INR T /\
    source_nthOption nds j=SOME nd /\
    source_posFieldOrigin r normalEnv ctx(source_posGroupStack ctx(source_posAnc u)(source_keyLevels(source_posKey u))(source_keyArgs(source_posKey u))(source_posGroup u))((source_hiAt ctx(LENGTH(source_posAnc u))+LENGTH(source_posGroup u))+j)nd ts /\
    source_eraseFVarTys f=source_eraseFVarTys(source_replaceFVars
     (source_fieldOpenImages(source_nestHoleImg ctx(source_posGroupStack ctx(source_posAnc u)(source_keyLevels(source_posKey u))(source_keyArgs(source_posKey u))(source_posGroup u)))(source_hiAt ctx(LENGTH(source_posAnc u))+LENGTH(source_posGroup u))(source_bs_nP p+source_blockK p))nd)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`normalEnv:kenv`;`env:kenv`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
    `roots:source_pos_tree list`;`u:source_pos_tree`;`cs:(constant_val#num)list`;`cv:constant_val`;`nf:num`;
    `crest:kexpr`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`ts:source_pos_tree list`;
    `p:source_block_shape`;`tys:kexpr list`;`classes:source_target_major list`;`generated:source_target_major list`;
    `major:source_target_major`;`rd:source_class_read`;`c:num`;`out:source_class_ctor`;`j:num`;`t:num`;`tele:num`]SOURCE_POS_GENERATED_NODE_K53) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `tail:kexpr`
    (X_CHOOSE_THEN `doms:kexpr list`(X_CHOOSE_THEN `leaf:kexpr`
     (X_CHOOSE_THEN `ds:kexpr list`(X_CHOOSE_THEN `f:kexpr` STRIP_ASSUME_TAC))))))] THEN
  SUBGOAL_THEN `LENGTH(nds:kexpr list)=nf` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`normalEnv:kenv`;`ctx:source_nest_ctx`;`source_posGroupStack ctx(source_posAnc u)(source_keyLevels(source_posKey u))(source_keyArgs(source_posKey u))(source_posGroup u)`;
     `source_hiAt ctx(LENGTH(source_posAnc u))+LENGTH(source_posGroup u)`;`nf:num`;`0`;`crest:kexpr`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;
     `ts:source_pos_tree list`]SOURCE_POS_TELE_SHAPE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;SIMP_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_ctorKinds out)=nf` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
     `generated:source_target_major list`;`c:num`;`(cv:constant_val,nf:num)`;`out:source_class_ctor`]
     SOURCE_CLASS_CTOR_FIELDS) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;SIMP_TAC[SND]];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(nds:kexpr list)j=SOME(EL j nds)` ASSUME_TAC THENL
   [SUBGOAL_THEN `j<LENGTH(nds:kexpr list)` ASSUME_TAC THENL
     [MP_TAC(REWRITE_RULE[SOURCE_NTH_OPTION_RUN](ASSUME
       `source_nthOption(source_ctorKinds out)j=SOME(SourceFieldRecursive t tele)`)) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ASM_REWRITE_TAC[SOURCE_NTH_OPTION]];ALL_TAC] THEN
  SUBGOAL_THEN `source_posFieldOrigin r normalEnv ctx(source_posGroupStack ctx(source_posAnc u)(source_keyLevels(source_posKey u))(source_keyArgs(source_posKey u))(source_posGroup u))((source_hiAt ctx(LENGTH(source_posAnc u))+LENGTH(source_posGroup u))+j)(EL j nds)ts` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`normalEnv:kenv`;`ctx:source_nest_ctx`;`source_posGroupStack ctx(source_posAnc u)(source_keyLevels(source_posKey u))(source_keyArgs(source_posKey u))(source_posGroup u)`;
     `source_hiAt ctx(LENGTH(source_posAnc u))+LENGTH(source_posGroup u)`;`nf:num`;`0`;`crest:kexpr`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;
     `ts:source_pos_tree list`;`j:num`;`EL j(nds:kexpr list)`]SOURCE_POS_TELE_FIELD_ORIGIN) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `source_eraseFVarTys f=source_eraseFVarTys(source_replaceFVars
     (source_fieldOpenImages(source_nestHoleImg ctx(source_posGroupStack ctx(source_posAnc u)(source_keyLevels(source_posKey u))(source_keyArgs(source_posKey u))(source_posGroup u)))(source_hiAt ctx(LENGTH(source_posAnc u))+LENGTH(source_posGroup u))(source_bs_nP p+source_blockK p))(EL j nds))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`normalEnv:kenv`;`env:kenv`;`ctx:source_nest_ctx`;`source_posGroupStack ctx(source_posAnc u)(source_keyLevels(source_posKey u))(source_keyArgs(source_posKey u))(source_posGroup u)`;
     `source_hiAt ctx(LENGTH(source_posAnc u))+LENGTH(source_posGroup u)`;`nf:num`;`crest:kexpr`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`ts:source_pos_tree list`;
     `p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;`generated:source_target_major list`;`c:num`;
     `cv:constant_val`;`out:source_class_ctor`;`source_keyLevels(source_posKey u)`;`source_keyArgs(source_posKey u)`;
     `fvs:kexpr list`;`tail:kexpr`;`ds:kexpr list`;`j:num`;`EL j(nds:kexpr list)`;`f:kexpr`]
     SOURCE_POS_CLASSIFIED_FIELD_ERASURE) THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`fvs:kexpr list`;`tail:kexpr`;`doms:kexpr list`;`leaf:kexpr`;`ds:kexpr list`;`f:kexpr`;`EL j(nds:kexpr list)`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_positivity_k53_field_origin_theorems=["SOURCE_POS_GENERATED_K53_FIELD_ORIGIN",SOURCE_POS_GENERATED_K53_FIELD_ORIGIN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY K53 FIELD ORIGIN VERIFIED] %s\n%!" name)source_positivity_k53_field_origin_theorems;;
