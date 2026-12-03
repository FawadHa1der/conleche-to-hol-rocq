(* A real positivity frame selects its prior stored block and every named
   member from actual group traversal, including root-cache reuse. *)
open Con_leche;;
open Source_positivity_frame_origin;;
open Source_stored_group_selection;;
open Source_group_former_lookup;;
open Source_stored_lfp_names;;
open Source_stored_lfp_domain_state;;
open Source_stored_lfp_shape;;
open Source_stored_ctor_syntax_state;;
open Source_stored_ctor_return_guards;;
open Source_stored_ctor_results;;
open Source_stored_container_parameters;;
let SOURCE_POS_FRAME_STORED_MEMBER = prove
 (`!S env cval blocks r ctx anc us ds grp ts n np local.
   source_lfpSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\ source_ctxFind ctx=Env_find env /\
   source_posDeriv r env ctx(SourcePosFrame anc us ds grp)ts /\ MEM n(MAP FST grp) /\
   source_nestContainer ctx n=SOME(np,local) ==>
   ?D m cv caps.
    MEM D blocks /\ source_lfpFormerRecord S D env cval /\ source_lfpTableShape D /\
    source_lfpConstructorDomains S D env /\ source_lfpCtorSyntax D env /\
    source_lfpCtorReturnGuards D env /\ source_lfpCtorResults D env /\
    source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
    (!c. MEM c(MAP FST grp) <=> MEM c(source_lfpNames D)) /\
    source_nthOption(source_lfpNames D)m=SOME n /\ source_lfpFormerEntry D env m n cv caps /\
    np=LENGTH(source_lfpParams D)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpFormerState S env cval blocks` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_SUPPORTED_STATE;SOURCE_LFP_READING_STATE];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`anc:source_nest_hole list`;
   `us:klevel list`;`ds:kexpr list`;`grp:(kname#kexpr)list`;`ts:source_pos_tree list`]SOURCE_POS_FRAME_ORIGIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `seed:kname`(X_CHOOSE_THEN `cty:kexpr`
   (X_CHOOSE_THEN `cs:(constant_val#num)list`(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`source_hiAt ctx(LENGTH(anc:source_nest_hole list))`;
   `us:klevel list`;`ds:kexpr list`;`seed:kname`;`cty:kexpr`;`grp:(kname#kexpr)list`;
   `LENGTH(ds:kexpr list)`;`cs:(constant_val#num)list`]SOURCE_NEST_GROWN_SEED_LOOKUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `seedcv:constant_val`(X_CHOOSE_THEN `seedcaps:ind_caps` ASSUME_TAC)) THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
   `ctx:source_nest_ctx`;`seed:kname`;`seedcv:constant_val`;`seedcaps:ind_caps`;`source_hiAt ctx(LENGTH(anc:source_nest_hole list))`;
   `us:klevel list`;`ds:kexpr list`;`cty:kexpr`;`grp:(kname#kexpr)list`]SOURCE_STORED_GROUP_SELECTED) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];DISCH_THEN(X_CHOOSE_THEN `D:source_lfp_datum` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `source_nthOption(source_lfpNames D)(source_lfpMember D n)=SOME n /\
    source_lfpMember D n<source_lfpMembers D` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_MEMBER_SELECTED THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?cv caps. source_lfpFormerEntry D env(source_lfpMember D n)n cv caps`
   (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_SYNTAX];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpTableShape D /\ source_lfpConstructorDomains S D env /\
    source_lfpCtorSyntax D env /\ source_lfpCtorReturnGuards D env /\ source_lfpCtorResults D env /\
    source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `source_lfpSupportedState S env cval blocks` THEN
    REWRITE_TAC[SOURCE_LFP_SUPPORTED_STATE;SOURCE_LFP_READING_STATE;
      SOURCE_LFP_SHAPE_COVERAGE;SOURCE_LFP_CONSTRUCTOR_COVERAGE;SOURCE_LFP_CTOR_SYNTAX_COVERAGE;
      SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE;SOURCE_LFP_CTOR_RESULT_COVERAGE;SOURCE_LFP_NAME_COVERAGE] THEN
    ASM_MESON_TAC[SOURCE_LFP_SHAPE_COVERAGE;SOURCE_LFP_CTOR_SYNTAX_COVERAGE;
      SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE;SOURCE_LFP_CTOR_RESULT_COVERAGE];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`D:source_lfp_datum`;`source_lfpMember D n`;`cv:constant_val`;`caps:ind_caps`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_LFP_STORED_CONTAINER_PARAMETERS THEN
  MAP_EVERY EXISTS_TAC[`S:st_ops`;`env:kenv`;`ctx:source_nest_ctx`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
   `source_lfpMember D n`;`local:(constant_val#num)list`] THEN ASM_REWRITE_TAC[]);;
let source_positivity_frame_selection_theorems=["SOURCE_POS_FRAME_STORED_MEMBER",SOURCE_POS_FRAME_STORED_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY FRAME SELECTION VERIFIED] %s\n%!" name)source_positivity_frame_selection_theorems;;
