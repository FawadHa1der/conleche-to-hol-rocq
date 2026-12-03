(* Exact executed hole comparison and name select the concrete owner
   relation. The owner may be a different mutual member from its key head. *)
open Con_leche;;
open Source_positivity_restored_owner_tag;;
open Source_positivity_k53_executed_hole_key;;
let SOURCE_POS_K53_HOLE_CHECKED_TAG = prove
 (`!S cval env phi r target p pfvs cvs extra ctx blocks current rows initial dt target0 b node D m n cv caps
   prog ls ds hi reference vars g rd rho prefix fields c idx y major stack d nf leafDepth leaf roots f openDepth field tele majDom walked ys result slot ty.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\ source_boundVariables pfvs /\
   GSat S cval env(source_variableContext pfvs)phi(source_dropFrame extra target) /\ source_memberNames p=MAP cv_name cvs /\
   ALL(\cv. cv_lparams cv=source_blockLps p /\ source_closedWithParams(source_blockLps p)(cv_type cv) /\
     ?caps. Env_find env(cv_name cv)=SOME(CIIndAll cv caps))cvs /\
   ~(b=0) /\ node=source_posIndexedNode rows b /\ D=source_posDatum blocks current rows b /\
   prog=source_posAnc node /\ ls=source_keyLevels(source_posKey node) /\ ds=source_keyArgs(source_posKey node) /\
   source_lfpFormerRecords S env cval(APPEND blocks[current]) /\ MEM D(APPEND blocks[current]) /\
   MEM(source_keyName(source_posKey node))(source_lfpNames D) /\ MEM n(source_lfpNames D) /\
   m=source_lfpMember D n /\ hi=source_hiAt ctx(LENGTH prog) /\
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
   getAppFn leaf=EFVar slot ty /\
   source_fieldOpenImages f d openDepth slot=
    SOME(mkAppN(EConst n ls)(MAP(source_replaceFVars(source_nestHoleImg ctx prog))ds)) /\
   LENGTH ds=LENGTH(source_majorArgs major) ==>
   source_posCheckedClassTag S cval env phi ctx blocks current rows initial dt target0
    (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)
    (source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S cval env phi rho prefix g rd)
    (source_storedClassMember(APPEND blocks[current])g rd)r env p(MAP cv_type cvs)(source_storedClassMajor g rd)
    b m idx y(c_unionTagged(st_core S)c idx y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`MAP cv_type(cvs:constant_val list)`;
   `major:source_target_major`;`ctx:source_nest_ctx`;`stack:source_nest_hole list`;`d:num`;`nf:kexpr`;
   `leafDepth:num`;`leaf:kexpr`;`roots:source_pos_tree list`;`f:num->kexpr option`;`openDepth:num`;`field:kexpr`;
   `tele:kexpr list`;`majDom:kexpr`;`walked:kexpr`;`ys:kexpr list`;`result:kexpr`;`slot:num`;`ty:kexpr`;
   `n:kname`;`ls:klevel list`;`MAP(source_replaceFVars(source_nestHoleImg ctx prog))(ds:kexpr list)`]
   SOURCE_POS_K53_EXECUTED_HOLE_KEY) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REWRITE_TAC[LENGTH_MAP] THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ASSUME `source_majorOpeners major=pfvs`] THEN STRIP_TAC] THEN
  ASSUME_TAC(SYM(ASSUME `n=source_majorInd major`)) THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_POS_RESTORED_OWNER_TAG)))SOURCE_POS_RESTORED_OWNER_TAG) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let source_positivity_k53_hole_checked_tag_theorems=["SOURCE_POS_K53_HOLE_CHECKED_TAG",SOURCE_POS_K53_HOLE_CHECKED_TAG];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY K53 HOLE CHECKED TAG VERIFIED] %s\n%!" name)source_positivity_k53_hole_checked_tag_theorems;;
