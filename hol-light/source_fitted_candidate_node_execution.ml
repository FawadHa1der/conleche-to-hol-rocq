(* A constructor selected in the generation store is the same raw row
   traversed by the earlier checked positivity node. No carrier decoding. *)
open Con_leche;;
open Source_stored_group_row_coverage;;
open Source_resolution_reading;;
open Source_resolution_syntax;;
open Source_declaration_checks;;
open Source_positivity_frame_origin;;
open Source_positivity_node_frames;;
open Source_positivity_node_ctor_execution;;
let SOURCE_LFP_RETAINED_GROUP_ROW = prove
 (`!S D env cval next out ctx names np cs m j fs cv nf.
   source_lfpFormerSyntax D env /\ source_lfpConstructorDomains S D env /\
   source_lfpCtorReturnGuards D env /\ source_ctxFind ctx=Env_find env /\
   (!name. MEM name(source_lfpNames D) ==> MEM name names) /\
   source_nestGroupCtors ctx np names=INR cs /\
   source_retainedNames cval env next out /\
   m<source_lfpMembers D /\ source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
   Env_find out(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) ==>
   MEM(cv,nf)cs /\
   Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
   source_lfpCtorDomain S D m j cv nf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`ctx:source_nest_ctx`;`names:kname list`;
   `np:num`;`cs:(constant_val#num)list`;`m:num`;`j:num`;`fs:kexpr list`]SOURCE_LFP_GROUP_ROW_COVERAGE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `oldcv:constant_val`(X_CHOOSE_THEN `oldnf:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `cv_name oldcv=cv_name cv` ASSUME_TAC THENL
   [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  MP_TAC(SPEC `cv_name oldcv`(REWRITE_RULE[SOURCE_RETAINED_NAMES]
   (ASSUME `source_retainedNames(cval:kname->(kname->num)->V)env next out`))) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SOURCE_RESOLVED;
     ASSUME `Env_find env(cv_name oldcv)=SOME(CICtor oldcv(LENGTH(source_lfpParams D))oldnf)`;
     distinctness "option"];ALL_TAC] THEN
  DISCH_THEN(fun th->MP_TAC(CONJUNCT1 th)) THEN
  REWRITE_TAC[ASSUME `Env_find env(cv_name oldcv)=SOME(CICtor oldcv(LENGTH(source_lfpParams D))oldnf)`;
   ASSUME `cv_name oldcv=cv_name cv`;
   ASSUME `Env_find out(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf)`;
   injectivity "option";injectivity "constant_info"] THEN
  STRIP_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_FITTED_CANDIDATE_NODE_EXECUTION = prove
 (`!S D env cval next out ctx r t m j fs cv nf.
   source_lfpFormerSyntax D env /\ source_lfpConstructorDomains S D env /\
   source_lfpCtorReturnGuards D env /\ source_ctxFind ctx=Env_find env /\
   (!name. MEM name(source_lfpNames D) ==> MEM name(MAP FST(source_posGroup t))) /\
   source_posNodeFrame r env ctx t /\ source_retainedNames cval env next out /\
   m<source_lfpMembers D /\ source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
   Env_find out(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) ==>
   ?cs. source_nestGroupCtors ctx(LENGTH(source_keyArgs(source_posKey t)))(MAP FST(source_posGroup t))=INR cs /\
    MEM(cv,nf)cs /\
    Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
    source_lfpCtorDomain S D m j cv nf /\
    source_posCtorExecution r env ctx
     (source_posGroupStack ctx(source_posAnc t)(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))(source_posGroup t))
     (source_hiAt ctx(LENGTH(source_posAnc t))+LENGTH(source_posGroup t))
     (source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))(MAP FST(source_posGroup t))
     (source_mapIdx(\i p. EFVar(source_hiAt ctx(LENGTH(source_posAnc t))+i)(SND p))(source_posGroup t))cv nf(source_posKids t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`source_posAnc t`;
    `source_keyLevels(source_posKey t)`;`source_keyArgs(source_posKey t)`;`source_posGroup t`;`source_posKids t`]
    SOURCE_POS_FRAME_ORIGIN) THEN
  ANTS_TAC THENL
   [ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[SOURCE_POS_NODE_FRAME](ASSUME `source_posNodeFrame r env ctx t`)));ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `name:kname`(X_CHOOSE_THEN `cty:kexpr`
   (X_CHOOSE_THEN `cs:(constant_val#num)list`(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
   `next:kname->(kname->num)->V`;`out:kenv`;`ctx:source_nest_ctx`;`MAP FST(source_posGroup t)`;
   `LENGTH(source_keyArgs(source_posKey t))`;`cs:(constant_val#num)list`;`m:num`;`j:num`;`fs:kexpr list`;
   `cv:constant_val`;`nf:num`]SOURCE_LFP_RETAINED_GROUP_ROW) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  EXISTS_TAC `cs:(constant_val#num)list` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_POS_NODE_CTOR_EXECUTION THEN EXISTS_TAC `cs:(constant_val#num)list` THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_fitted_candidate_node_execution_theorems=[
 "SOURCE_LFP_RETAINED_GROUP_ROW",SOURCE_LFP_RETAINED_GROUP_ROW;
 "SOURCE_FITTED_CANDIDATE_NODE_EXECUTION",SOURCE_FITTED_CANDIDATE_NODE_EXECUTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED CANDIDATE NODE EXECUTION VERIFIED] %s\n%!" name)source_fitted_candidate_node_execution_theorems;;
