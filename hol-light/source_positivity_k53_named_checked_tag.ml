(* Exact K.53 execution supplies both the callee name and the restored
   child-key comparison used by the concrete occurrence relation. *)
open Con_leche;;
open Source_positivity_restored_named_tag;;
open Source_positivity_k53_named_child_key;;
open Source_positivity_k53_key_names;;
open Source_nest_syntax;;
open Source_nest_records;;
let SOURCE_POS_K53_NAMED_CHECKED_TAG = prove
 (`!S cval env phi r target p pfvs cvs extra ctx blocks current rows initial dt target0 b node D m n cv caps
   prog ls ds hi reference vars g rd rho prefix fields c idx y major stack d nf leafDepth leaf roots f openDepth field tele majDom walked ys result normalEnv name leafLevels.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\ source_boundVariables pfvs /\
   GSat S cval env(source_variableContext pfvs)phi(source_dropFrame extra target) /\ source_memberNames p=MAP cv_name cvs /\
   ALL(\cv. cv_lparams cv=source_blockLps p /\ source_closedWithParams(source_blockLps p)(cv_type cv) /\
     ?caps. Env_find env(cv_name cv)=SOME(CIIndAll cv caps))cvs /\
   ~(b=0) /\ node=source_posIndexedNode rows b /\ D=source_posDatum blocks current rows b /\
   prog=source_posAnc node /\ ls=source_keyLevels(source_posKey node) /\ ds=source_keyArgs(source_posKey node) /\
   n=source_keyName(source_posKey node) /\ m=source_lfpMember D n /\ hi=source_hiAt ctx(LENGTH prog) /\
   reference=source_posReadback S cval env phi ctx prog dt target0 /\
   source_lfpFormerRecord S D env cval /\ source_lfpFormerEntry D env m n cv caps /\
   source_nthOption(source_lfpNames D)m=SOME n /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_lfpKeyContextAt S D env cval phi ls ds hi vars reference /\
   source_partialImages S cval env phi(source_nestHoleImg ctx prog)hi(LENGTH(pfvs:kexpr list)+extra)reference target /\
   source_generationReady g /\ major=source_storedClassMajor g rd c /\
   source_majorOpeners major=pfvs /\
   LENGTH(source_majorArgs major)=LENGTH(source_lfpParams D) /\
   target=source_consValues fields(source_consValues prefix rho) /\
   LENGTH(pfvs:kexpr list)+extra=LENGTH(source_genPrefix g)+LENGTH(fields:V list) /\
   st_mem S(c_unionTagged(st_core S)c idx y)(source_fittedClassUnion S(LENGTH(source_readClasses rd))
    (source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)
    (source_storedClassParams S cval env phi rho prefix g rd)(source_storedClassMember(APPEND blocks[current])g rd)) /\
   source_posScopedPath ctx stack d nf leafDepth leaf /\ source_posFieldLeaf ctx stack leaf roots /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH stack))leaf /\
   source_hiAt ctx(LENGTH stack)<=d /\
   (!i h. f i=SOME h ==> source_bvarBound h=0) /\
   (!i. i<source_hiAt ctx(LENGTH stack) ==> f i=source_nestHoleImg ctx stack i) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars f nf) /\
   source_targetK53 r env p(MAP cv_type cvs)major tele majDom field=INR T /\
   source_stripPis(LENGTH tele)walked=SOME(tele,majDom) /\
   source_openPisAtFvars(LENGTH tele)walked openDepth=SOME(ys,result) /\ source_classLeafAt major majDom /\
   source_posNodeFrame r normalEnv ctx node /\ source_posOcc node=stack /\
   source_posKey node=SourceNestKey name leafLevels(source_take(LENGTH(source_majorArgs major))(getAppArgs leaf)) /\
   getAppFn leaf=EConst name leafLevels ==>
   source_posCheckedClassTag S cval env phi ctx blocks current rows initial dt target0
    (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)
    (source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S cval env phi rho prefix g rd)
    (source_storedClassMember(APPEND blocks[current])g rd)r env p(MAP cv_type cvs)(source_storedClassMajor g rd)
    b m idx y(c_unionTagged(st_core S)c idx y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`MAP cv_type(cvs:constant_val list)`;
   `major:source_target_major`;`ctx:source_nest_ctx`;`stack:source_nest_hole list`;`d:num`;`nf:kexpr`;
   `leafDepth:num`;`leaf:kexpr`;`roots:source_pos_tree list`;`f:num->kexpr option`;`openDepth:num`;`field:kexpr`;
   `tele:kexpr list`;`majDom:kexpr`;`walked:kexpr`;`ys:kexpr list`;`result:kexpr`]SOURCE_POS_K53_KEY_NAMES) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(CONJUNCTS_THEN2(MP_TAC o SPECL[`name:kname`;`leafLevels:klevel list`])(K ALL_TAC)) THEN
   ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_TAC]] THEN
  SUBGOAL_THEN `source_majorInd major=n` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `n=source_keyName(source_posKey node)`;
     ASSUME `source_posKey node=SourceNestKey name leafLevels(source_take(LENGTH(source_majorArgs major))(getAppArgs leaf))`;
     SOURCE_KEYNAME;ASSUME `name=source_majorInd major`];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`MAP cv_type(cvs:constant_val list)`;
   `major:source_target_major`;`ctx:source_nest_ctx`;`stack:source_nest_hole list`;`d:num`;`nf:kexpr`;
   `leafDepth:num`;`leaf:kexpr`;`roots:source_pos_tree list`;`f:num->kexpr option`;`openDepth:num`;`field:kexpr`;
   `tele:kexpr list`;`majDom:kexpr`;`walked:kexpr`;`ys:kexpr list`;`result:kexpr`;`normalEnv:kenv`;
   `node:source_pos_tree`;`name:kname`;`leafLevels:klevel list`]SOURCE_POS_K53_NAMED_CHILD_KEY) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[ASSUME `source_majorOpeners major=pfvs`;GSYM(ASSUME `ls=source_keyLevels(source_posKey node)`);
    GSYM(ASSUME `ds=source_keyArgs(source_posKey node)`);GSYM(ASSUME `prog=source_posAnc node`)] THEN DISCH_TAC] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_POS_RESTORED_NAMED_TAG)))SOURCE_POS_RESTORED_NAMED_TAG) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let source_positivity_k53_named_checked_tag_theorems=["SOURCE_POS_K53_NAMED_CHECKED_TAG",SOURCE_POS_K53_NAMED_CHECKED_TAG];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY K53 NAMED CHECKED TAG VERIFIED] %s\n%!" name)source_positivity_k53_named_checked_tag_theorems;;
