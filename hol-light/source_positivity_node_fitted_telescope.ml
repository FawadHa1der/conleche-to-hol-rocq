(* Actual constructor selection and its executed checks supply the candidate
   field telescope; no true-carrier fit is required. *)
open Con_leche;;
open Source_positivity_node_ctor_execution;;
open Source_positivity_ctor_execution;;
open Source_positivity_candidate_crest;;
open Source_positivity_group_derived_fit;;
open Source_positivity_stack_variables;;
open Source_parameter_key_context;;
open Source_variable_type_context;;
open Source_stored_ctor_syntax;;
open Source_stored_ctor_return_guards;;
open Source_constants;;
open Source_hole_spines;;
open Source_type_context;;
open Source_positivity_tree;;
open Source_nest_records;;
open Source_syntax;;
open Source_bulk_syntax;;
open Source_positivity_readback_context;;
let SOURCE_POS_NODE_FITTED_TELESCOPE = prove
 (`!S D env cval phi r ctx base t rho X cs cv nf m j fs idx fields.
   SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\ source_callsSound S cval env phi r /\
   source_lfpFormerRecord S D env cval /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_ctxFind ctx=Env_find env /\ LENGTH base=source_hiAt ctx 0 /\
   (!name. MEM name(MAP FST(source_posGroup t)) <=> MEM name(source_lfpNames D)) /\
   source_posNodeFrame r env ctx t /\ source_posInstNode ctx t /\
   source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))(source_hiAt ctx(LENGTH(source_posAnc t)))
    (source_posStackVariables ctx(source_posAnc t)base)rho /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t))))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))(source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))rho))X /\
   source_nestGroupCtors ctx(LENGTH(source_keyArgs(source_posKey t)))(MAP FST(source_posGroup t))=INR cs /\ MEM(cv,nf)cs /\
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\
   source_lfpCtorUniform D cv /\ source_lfpCtorCanonicalSupport D cv /\
   source_lfpCtorReturnGuard D m cv nf /\ source_lfpCtorResult D m j cv nf /\
   source_nameNodup(source_lfpNames D) /\ LENGTH(source_keyLevels(source_posKey t))=LENGTH(source_lfpLparams D) /\
   source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_lfpFit S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))(source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))rho)X m idx j fields ==>
   ?crest ty u ks nds body children.
    source_nestCrest(MAP FST(source_posGroup t))(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))(source_mapIdx(\i p. EFVar((source_hiAt ctx(LENGTH(source_posAnc t)))+i)(SND p))(source_posGroup t))
     (source_instantiateLevels(cv_lparams cv)(source_keyLevels(source_posKey t))(cv_type cv))=SOME crest /\
    source_call_infer r env((source_hiAt ctx(LENGTH(source_posAnc t)))+LENGTH(source_posGroup t))crest=INR ty /\ source_ensureSort r env((source_hiAt ctx(LENGTH(source_posAnc t)))+LENGTH(source_posGroup t))ty=INR u /\
    source_posDeriv r env ctx(SourcePosTele(source_posGroupStack ctx(source_posAnc t)(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))(source_posGroup t))((source_hiAt ctx(LENGTH(source_posAnc t)))+LENGTH(source_posGroup t))nf 0 crest ks nds body)children /\
    (!child. MEM child children ==> MEM child(source_posKids t)) /\
    source_framedTypeAt S cval env phi(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))(source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))rho)X(source_posGroup t))rho)((source_hiAt ctx(LENGTH(source_posAnc t)))+LENGTH(source_posGroup t))crest /\
    source_spineFit S cval env phi(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))(source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))rho)X(source_posGroup t))rho)(source_readFields((source_hiAt ctx(LENGTH(source_posAnc t)))+LENGTH(source_posGroup t))nds)fields /\
    source_indexValue S cval env phi(source_lfpIndexLevel D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))m)
     (source_consValues fields(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))(source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))rho)X(source_posGroup t))rho))(MAP(source_readAt(((source_hiAt ctx(LENGTH(source_posAnc t)))+LENGTH(source_posGroup t))+nf))(getAppArgs body))=idx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`t:source_pos_tree`;
   `cs:(constant_val#num)list`;`cv:constant_val`;`nf:num`]SOURCE_POS_NODE_CTOR_EXECUTION) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[SOURCE_POS_CTOR_EXECUTION] THEN
  DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `u:klevel`
   (X_CHOOSE_THEN `ks:source_nest_kind list`(X_CHOOSE_THEN `nds:kexpr list`(X_CHOOSE_THEN `body:kexpr`
    (X_CHOOSE_THEN `children:source_pos_tree list` STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `cv_lparams cv=source_lfpLparams D /\ source_nameNodup(source_lfpLparams D)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CTOR_RETURN_GUARD];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange(source_instantiateLevels(cv_lparams cv)(source_keyLevels(source_posKey t))(cv_type cv))=0 /\
   source_bvarBound(source_instantiateLevels(cv_lparams cv)(source_keyLevels(source_posKey t))(cv_type cv))=0` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INSTANTIATE_CLOSED THEN ASM_MESON_TAC[SOURCE_LFP_CTOR_RAW_SYNTAX];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
   `r:source_calls`;`ctx:source_nest_ctx`;`base:kexpr list`;`t:source_pos_tree`;`rho:num->V`;`X:num->V`;
   `source_instantiateLevels(cv_lparams cv)(source_keyLevels(source_posKey t))(cv_type cv)`;`crest:kexpr`;`ty:kexpr`;`u:klevel`]
   SOURCE_POS_NODE_CANDIDATE_CREST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];DISCH_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_posStackVariables ctx(source_posGroupStack ctx(source_posAnc t)(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))(source_posGroup t))base)=(source_hiAt ctx(LENGTH(source_posAnc t)))+LENGTH(source_posGroup t)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_POS_STACK_VARIABLES_LENGTH;SOURCE_POS_GROUP_STACK_HI];ALL_TAC] THEN
  SUBGOAL_THEN `source_framedTypeAt S cval env phi(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))(source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))rho)X(source_posGroup t))rho)((source_hiAt ctx(LENGTH(source_posAnc t)))+LENGTH(source_posGroup t))crest` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
     `source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))(source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))rho)X(source_posGroup t))rho`;`source_posStackVariables ctx(source_posGroupStack ctx(source_posAnc t)(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))(source_posGroup t))base`;`crest:kexpr`]SOURCE_VARIABLE_TYPE_FRAMED) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_keyArgs(source_posKey t))=LENGTH(source_lfpParams D) /\
   ALL(\e. source_fvarRange e<=(source_hiAt ctx(LENGTH(source_posAnc t))) /\ source_bvarBound e=0)(source_keyArgs(source_posKey t)) /\
   source_lfpParamSat S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))(source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))rho)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))(source_hiAt ctx(LENGTH(source_posAnc t)))
     (source_posStackVariables ctx(source_posAnc t)base)rho` THEN
    REWRITE_TAC[SOURCE_LFP_KEY_CONTEXT_AT] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH;LENGTH_MAP];
      REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
      ASM_MESON_TAC[ALL_MEM;SOURCE_FRAME;SOURCE_WSCOPED_RANGE];FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cv:constant_val`;`cval:kname->(kname->num)->V`;`env:kenv`;
   `source_keyLevels(source_posKey t)`;`source_keyArgs(source_posKey t)`;`source_posGroup t`;`source_hiAt ctx(LENGTH(source_posAnc t))`;`rho:num->V`;`X:num->V`;`m:num`;`j:num`;`fs:kexpr list`;`nf:num`;
   `crest:kexpr`;`phi:kname->num`;`fields:V list`;`idx:V`;`r:source_calls`;`ctx:source_nest_ctx`;`source_posGroupStack ctx(source_posAnc t)(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))(source_posGroup t)`;
   `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`children:source_pos_tree list`]SOURCE_LFP_GROUP_DERIVED_FIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC[`crest:kexpr`;`ty:kexpr`;`u:klevel`;`ks:source_nest_kind list`;`nds:kexpr list`;
   `body:kexpr`;`children:source_pos_tree list`] THEN ASM_REWRITE_TAC[ADD_ASSOC] THEN FIRST_ASSUM(fun th->ACCEPT_TAC(REWRITE_RULE[ADD_ASSOC]th)));;
let source_positivity_node_fitted_telescope_theorems=["SOURCE_POS_NODE_FITTED_TELESCOPE",SOURCE_POS_NODE_FITTED_TELESCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY NODE FITTED TELESCOPE VERIFIED] %s\n%!" name)source_positivity_node_fitted_telescope_theorems;;
