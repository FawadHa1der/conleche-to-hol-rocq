(* The actual pre-constructor lookup scope suffices for every named frame.
   A frame containing an outside name cannot be seeded by a current root. *)
open Con_leche;;
open Source_positivity_frame_origin;;
open Source_stored_group_selection;;
open Source_stored_prior_group;;
open Source_stored_prior_records;;
open Source_positivity_stage_scope;;
open Source_group_former_lookup;;
open Source_stored_lfp_names;;
open Source_stored_lfp_domain_state;;
open Source_stored_lfp_shape;;
open Source_stored_ctor_syntax_state;;
open Source_stored_ctor_return_guards;;
open Source_stored_ctor_results;;
open Source_stored_container_parameters;;
let SOURCE_POS_SCOPED_FRAME_STORED_MEMBER = prove
 (`!S env cval blocks r ctx anc us ds grp ts n np local.
   source_lfpStoredRecords S env cval blocks /\ source_posFormerScope env blocks(source_ctxNames ctx) /\
   ~MEM n(source_ctxNames ctx) /\ source_lfpShapeCoverage blocks /\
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
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`anc:source_nest_hole list`;
   `us:klevel list`;`ds:kexpr list`;`grp:(kname#kexpr)list`;`ts:source_pos_tree list`]SOURCE_POS_FRAME_ORIGIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `seed:kname`(X_CHOOSE_THEN `cty:kexpr`
   (X_CHOOSE_THEN `cs:(constant_val#num)list`(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`source_hiAt ctx(LENGTH(anc:source_nest_hole list))`;
   `us:klevel list`;`ds:kexpr list`;`seed:kname`;`cty:kexpr`;`grp:(kname#kexpr)list`;
   `LENGTH(ds:kexpr list)`;`cs:(constant_val#num)list`]SOURCE_NEST_GROWN_SEED_LOOKUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `seedcv:constant_val`(X_CHOOSE_THEN `seedcaps:ind_caps` ASSUME_TAC)) THEN
  SUBGOAL_THEN `Env_find env seed=SOME(CIIndAll seedcv seedcaps)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> ACCEPT_TAC(REWRITE_RULE[ASSUME `source_ctxFind ctx=Env_find env`]th));ALL_TAC] THEN
  SUBGOAL_THEN `?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME seed`
   (X_CHOOSE_THEN `D:source_lfp_datum`(X_CHOOSE_THEN `sm:num` STRIP_ASSUME_TAC)) THENL
   [ASM_CASES_TAC `?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME seed` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `MEM seed(source_ctxNames ctx) /\ caps_all seedcaps=source_ctxNames ctx` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `source_posFormerScope env blocks(source_ctxNames ctx)` THEN REWRITE_TAC[SOURCE_POS_FORMER_SCOPE] THEN
      DISCH_THEN(MP_TAC o SPECL[`seed:kname`;`seedcv:constant_val`;`seedcaps:ind_caps`]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `MAP FST(grp:(kname#kexpr)list)=CONS seed(source_nestFrameMates ctx seed)` ASSUME_TAC THENL
     [MP_TAC(SPECL[`source_nestFrameMates ctx seed`;`ctx:source_nest_ctx`;`source_hiAt ctx(LENGTH(anc:source_nest_hole list))`;
       `us:klevel list`;`ds:kexpr list`;`[(seed:kname,cty:kexpr)]`;`grp:(kname#kexpr)list`]SOURCE_NEST_GROW_GROUP_NAMES) THEN
      ASM_REWRITE_TAC[MAP;FST;APPEND];ALL_TAC] THEN
    SUBGOAL_THEN `source_nestBlockOf ctx seed=source_ctxNames ctx` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[SOURCE_NEST_BLOCK_OF];ALL_TAC] THEN
    UNDISCH_TAC `MEM(n:kname)(MAP FST(grp:(kname#kexpr)list))` THEN
    ASM_REWRITE_TAC[MEM;SOURCE_NEST_FRAME_MATES_OTHER] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpFormerRecord S D env cval` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_STORED_RECORDS;SOURCE_LFP_FORMER_RECORDS];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
   `ctx:source_nest_ctx`;`seed:kname`;`seedcv:constant_val`;`seedcaps:ind_caps`;`source_hiAt ctx(LENGTH(anc:source_nest_hole list))`;
   `us:klevel list`;`ds:kexpr list`;`cty:kexpr`;`grp:(kname#kexpr)list`;`sm:num`]SOURCE_LFP_LOCAL_GROUP_SELECTED) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];STRIP_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_lfpNames D)(source_lfpMember D n)=SOME n /\
    source_lfpMember D n<source_lfpMembers D` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_MEMBER_SELECTED THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?cv caps. source_lfpFormerEntry D env(source_lfpMember D n)n cv caps`
   (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_SYNTAX];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpTableShape D /\ source_lfpConstructorDomains S D env /\
    source_lfpCtorSyntax D env /\ source_lfpCtorReturnGuards D env /\ source_lfpCtorResults D env /\
    source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `source_lfpStoredRecords S env cval blocks` THEN
    REWRITE_TAC[SOURCE_LFP_STORED_RECORDS;
      SOURCE_LFP_SHAPE_COVERAGE;SOURCE_LFP_CONSTRUCTOR_COVERAGE;SOURCE_LFP_CTOR_SYNTAX_COVERAGE;
      SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE;SOURCE_LFP_CTOR_RESULT_COVERAGE;SOURCE_LFP_NAME_COVERAGE] THEN
    ASM_MESON_TAC[SOURCE_LFP_SHAPE_COVERAGE;SOURCE_LFP_CTOR_SYNTAX_COVERAGE;
      SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE;SOURCE_LFP_CTOR_RESULT_COVERAGE];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`D:source_lfp_datum`;`source_lfpMember D n`;`cv:constant_val`;`caps:ind_caps`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_LFP_STORED_CONTAINER_PARAMETERS THEN
  MAP_EVERY EXISTS_TAC[`S:st_ops`;`env:kenv`;`ctx:source_nest_ctx`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
   `source_lfpMember D n`;`local:(constant_val#num)list`] THEN ASM_REWRITE_TAC[]);;
let source_positivity_scoped_frame_selection_theorems=["SOURCE_POS_SCOPED_FRAME_STORED_MEMBER",SOURCE_POS_SCOPED_FRAME_STORED_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY SCOPED FRAME SELECTION VERIFIED] %s\n%!" name)source_positivity_scoped_frame_selection_theorems;;
