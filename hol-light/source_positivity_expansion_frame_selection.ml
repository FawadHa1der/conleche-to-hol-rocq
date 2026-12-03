(* A positive named occurrence excludes native nullary seeds and the current
   block, even when a cached frame uses another mutual-group seed. *)
open Con_leche;;
open Source_stored_lfp_state;;
open Source_stored_lfp_signature;;
open Source_positivity_frame_origin;;
open Source_stored_group_selection;;
open Source_stored_prior_group;;
open Source_stored_prior_records;;
open Source_positivity_expansion_scope;;
open Source_container_lookup_scope;;
open Source_group_former_lookup;;
open Source_nest_frames;;
open Source_stored_lfp_names;;
open Source_stored_lfp_domain_state;;
open Source_stored_lfp_shape;;
open Source_stored_ctor_syntax_state;;
open Source_stored_ctor_return_guards;;
open Source_stored_ctor_results;;
open Source_stored_container_parameters;;
let SOURCE_POS_EXPANSION_FRAME_STORED_MEMBER = prove
 (`!S env cval blocks r ctx anc us ds grp ts n np local.
   source_lfpStoredRecords S env cval blocks /\ source_posExpansionScope env blocks(source_ctxNames ctx) /\
   ~MEM n(source_ctxNames ctx) /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\ source_ctxFind ctx=Env_find env /\
   source_posDeriv r env ctx(SourcePosFrame anc us ds grp)ts /\ MEM n(MAP FST grp) /\
   source_nestContainer ctx n=SOME(np,local) /\ 0<np ==>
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
  SUBGOAL_THEN `MAP FST(grp:(kname#kexpr)list)=CONS seed(source_nestFrameMates ctx seed)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_nestFrameMates ctx seed`;`ctx:source_nest_ctx`;`source_hiAt ctx(LENGTH(anc:source_nest_hole list))`;
     `us:klevel list`;`ds:kexpr list`;`[(seed:kname,cty:kexpr)]`;`grp:(kname#kexpr)list`]SOURCE_NEST_GROW_GROUP_NAMES) THEN
    ASM_REWRITE_TAC[MAP;FST;APPEND];ALL_TAC] THEN
  SUBGOAL_THEN `?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME seed`
   (X_CHOOSE_THEN `D:source_lfp_datum`(X_CHOOSE_THEN `sm:num` STRIP_ASSUME_TAC)) THENL
   [MP_TAC(SPECL[`seed:kname`;`seedcv:constant_val`;`seedcaps:ind_caps`]
     (REWRITE_RULE[SOURCE_POS_EXPANSION_SCOPE](ASSUME `source_posExpansionScope env blocks(source_ctxNames ctx)`))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC(DISJ_CASES_THEN2 ACCEPT_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `nativeCtors:(constant_val#num)list` ASSUME_TAC)))) THENL
     [SUBGOAL_THEN `source_nestBlockOf ctx seed=source_ctxNames ctx` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[SOURCE_NEST_BLOCK_OF];ALL_TAC] THEN
      UNDISCH_TAC `MEM(n:kname)(MAP FST(grp:(kname#kexpr)list))` THEN
      ASM_REWRITE_TAC[MEM;SOURCE_NEST_FRAME_MATES_OTHER] THEN ASM_MESON_TAC[];
      SUBGOAL_THEN `n:kname=seed` ASSUME_TAC THENL
       [MP_TAC(ASSUME `caps_all seedcaps=[] \/ caps_all seedcaps=[seed]`) THEN
        DISCH_THEN DISJ_CASES_TAC THEN
        UNDISCH_TAC `MEM(n:kname)(MAP FST(grp:(kname#kexpr)list))` THEN
        ASM_REWRITE_TAC[MEM;SOURCE_NEST_FRAME_MATES_OTHER;SOURCE_NEST_BLOCK_OF] THEN MESON_TAC[];ALL_TAC] THEN
      SUBGOAL_THEN `source_targetCtorsOf env n=SOME(np,local)` ASSUME_TAC THENL
       [MP_TAC(SPECL[`ctx:source_nest_ctx`;`env:kenv`;`n:kname`]SOURCE_NEST_CONTAINER_TARGET) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(fun th->ACCEPT_TAC(REWRITE_RULE[th]
         (ASSUME `source_nestContainer ctx n=SOME(np,local)`)))];ALL_TAC] THEN
      MP_TAC(ASSUME `source_targetCtorsOf env seed=SOME(0,nativeCtors)`) THEN
      REWRITE_TAC[GSYM(ASSUME `n:kname=seed`);ASSUME `source_targetCtorsOf env n=SOME(np,local)`;
       injectivity "option";PAIR_EQ] THEN ASM_MESON_TAC[LT_REFL]];ALL_TAC] THEN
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
let source_positivity_expansion_frame_selection_theorems=["SOURCE_POS_EXPANSION_FRAME_STORED_MEMBER",SOURCE_POS_EXPANSION_FRAME_STORED_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY EXPANSION FRAME SELECTION VERIFIED] %s\n%!" name)source_positivity_expansion_frame_selection_theorems;;
