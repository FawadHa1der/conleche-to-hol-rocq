(* A restored mutual-member key selects the owner occurrence's concrete
   datum while retaining its own member index and actual generated tag. *)
open Con_leche;;
open Source_restored_fitted_key_checked_tag;;
open Source_checked_class_carrier;;
open Source_stored_class_extended_parameters;;
open Source_generated_stored_maps;;
open Source_positivity_graph_relation;;
open Source_positivity_admissible_values;;
open Source_positivity_selected_datum;;
open Source_stored_lfp_state;;
open Source_positivity_member_class_data;;
let SOURCE_POS_RESTORED_OWNER_TAG = prove
 (`!S cval env phi r target p pfvs cvs extra ctx blocks current rows initial dt target0 b node D m n cv caps
   prog ls ds hi reference vars g rd rho prefix fields c idx y major.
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
   source_majorInd major=n /\ source_majorOpeners major=pfvs /\
   LENGTH(source_majorArgs major)=LENGTH(source_lfpParams D) /\
   target=source_consValues fields(source_consValues prefix rho) /\
   LENGTH(pfvs:kexpr list)+extra=LENGTH(source_genPrefix g)+LENGTH(fields:V list) /\
   source_targetClassMatch r env p(MAP cv_type cvs)pfvs(source_majorLevels major)(source_majorArgs major)
    ls(MAP(source_replaceFVars(source_nestHoleImg ctx prog))ds)=INR T /\
   st_mem S(c_unionTagged(st_core S)c idx y)(source_fittedClassUnion S(LENGTH(source_readClasses rd))
    (source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)
    (source_storedClassParams S cval env phi rho prefix g rd)(source_storedClassMember(APPEND blocks[current])g rd)) ==>
   source_posCheckedClassTag S cval env phi ctx blocks current rows initial dt target0
    (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)
    (source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S cval env phi rho prefix g rd)
    (source_storedClassMember(APPEND blocks[current])g rd)r env p(MAP cv_type cvs)(source_storedClassMajor g rd)
    b m idx y(c_unionTagged(st_core S)c idx y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_storedClassData(APPEND blocks[current])g rd c=D` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
     `current:source_lfp_datum`;`rows:(source_pos_tree#num#num)list`;`b:num`;`D:source_lfp_datum`;
     `n:kname`;`g:source_class_gen`;`rd:source_class_read`;`c:num`]SOURCE_POS_NODE_MEMBER_CLASS_DATA) THEN
    REWRITE_TAC[GSYM(ASSUME `node=source_posIndexedNode rows b`);
     GSYM(ASSUME `major=source_storedClassMajor g rd c`)] THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     DISCH_THEN(CONJUNCTS_THEN2 ACCEPT_TAC(K ALL_TAC))];ALL_TAC] THEN
  SUBGOAL_THEN `source_storedClassMember(APPEND blocks[current])g rd c=m /\
   source_storedClassLevels(APPEND blocks[current])g rd phi c=Level_substFn phi(source_lfpLparams D)(source_majorLevels major)`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_STORED_CLASS_MEMBER;SOURCE_STORED_CLASS_LEVELS;
     ASSUME `source_storedClassData(APPEND blocks[current])g rd c=D`;
     GSYM(ASSUME `major=source_storedClassMajor g rd c`);ASSUME `source_majorInd major=n`;
     GSYM(ASSUME `m=source_lfpMember D n`)];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`LENGTH(source_readClasses rd)`;`source_storedClassData(APPEND blocks[current])g rd`;
   `source_storedClassLevels(APPEND blocks[current])g rd phi`;`source_storedClassParams S cval env phi rho prefix g rd`;
   `source_storedClassMember(APPEND blocks[current])g rd`;`c:num`;`idx:V`;`y:V`]SOURCE_FITTED_CLASS_TAG_PARTS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `source_lfpParameterCoherence S D` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_lfpFormerRecord S D env cval`) THEN REWRITE_TAC[SOURCE_LFP_FORMER_RECORD] THEN SIMP_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_storedClassParams S cval env phi rho prefix g rd c=
   source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi target)
    (source_majorArgs major))(\i. st_empty S)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
     `prefix:V list`;`g:source_class_gen`;`rd:source_class_read`;`c:num`;`fields:V list`]
     SOURCE_READY_STORED_EXTENDED_PARAMETERS) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[GSYM(ASSUME `major=source_storedClassMajor g rd c`);
      GSYM(ASSUME `target=source_consValues fields(source_consValues prefix rho)`);
      GSYM(ASSUME `LENGTH(pfvs:kexpr list)+extra=LENGTH(source_genPrefix g)+LENGTH(fields:V list)`)] THEN DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
   `target:num->V`;`p:source_block_shape`;`pfvs:kexpr list`;`cvs:constant_val list`;`source_majorLevels major`;
   `source_majorArgs major`;`ls:klevel list`;`ds:kexpr list`;`D:source_lfp_datum`;`m:num`;`n:kname`;
   `cv:constant_val`;`caps:ind_caps`;`extra:num`;`hi:num`;`reference:num->V`;`LENGTH(source_readClasses rd)`;
   `source_storedClassData(APPEND blocks[current])g rd`;`source_storedClassLevels(APPEND blocks[current])g rd phi`;
   `source_storedClassParams S cval env phi rho prefix g rd`;`source_storedClassMember(APPEND blocks[current])g rd`;
   `c:num`;`\i:num. st_empty S`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`source_storedClassMajor g rd`;
   `idx:V`;`y:V`;`vars:kexpr list`]SOURCE_RESTORED_FITTED_KEY_CHECKED_TAG) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[GSYM(ASSUME `major=source_storedClassMajor g rd c`)] THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REFL_TAC;
    REWRITE_TAC[SOURCE_POS_CHECKED_CLASS_TAG;SOURCE_POS_ANCESTOR;SOURCE_POS_LEVELS;SOURCE_POS_TRUE_FRAME;ASSUME `~(b=0)`;
     GSYM(ASSUME `node=source_posIndexedNode rows b`);GSYM(ASSUME `D=source_posDatum blocks current rows b`);
     GSYM(ASSUME `prog=source_posAnc node`);GSYM(ASSUME `ls=source_keyLevels(source_posKey node)`);
     GSYM(ASSUME `ds=source_keyArgs(source_posKey node)`);GSYM(ASSUME `hi=source_hiAt ctx(LENGTH(prog:source_nest_hole list))`);
     GSYM(ASSUME `reference=source_posReadback S cval env phi ctx prog dt target0`)] THEN DISCH_THEN ACCEPT_TAC]);;
let source_positivity_restored_owner_tag_theorems=["SOURCE_POS_RESTORED_OWNER_TAG",SOURCE_POS_RESTORED_OWNER_TAG];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY RESTORED OWNER TAG VERIFIED] %s\n%!" name)source_positivity_restored_owner_tag_theorems;;
