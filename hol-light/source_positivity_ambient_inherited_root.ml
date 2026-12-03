(* Comparison executes in genEnv; all candidate typing and readings
   remain in evalEnv, including the historical context lookup. These
   environments are independent and are never identified. *)
(* Actual nested-to-root calls derive their frozen root index fit from
   the selected root annotation, arbitrary satisfying ancestor valuation,
   and the checked installed-root parameter provenance. *)
open Con_leche;;
open Source_positivity_selected_datum;;
open Source_block_ambient_hole_root_checked_tag;;
open Source_root_field_open_image;;
open Source_positivity_k53_candidate_indices_at;;
open Source_checked_class_tag_indices;;
open Source_positivity_root_hole_values;;
open Source_positivity_root_hole_descent;;
open Source_generated_own_parameter_prefix;;
open Source_block_seed_parameter_shape;;
open Source_positivity_graph_relation;;
open Source_admissible_carrier_holes;;
open Source_stored_lfp_state;;
open Source_generated_stored_maps;;
open Source_block_telescope;;
open Source_graph_recursor_value;;
open Source_positivity_root_hole_target_at;;
open Source_positivity_graded_root_indices;;
open Source_checked_class_fit_from_owner;;
open Source_positivity_ambient_group_hole_descent;;
open Source_positivity_ambient_graph_relation;;
open Source_positivity_ambient_values;;
open Source_checked_class_tag_point;;
open Source_positivity_group_root_lookup;;
open Source_positivity_root_selected_metadata;;
open Source_positivity_ambient_root_stack_indices;;
open Source_positivity_ambient_root_parameters;;
open Source_positivity_admissible_values;;
open Source_positivity_stack_variables;;
open Source_stored_lfp_signature;;
open Source_block_bindings;;
open Source_block_crest;;
open Source_block_parameter_frames;;
open Source_stored_group_values;;
open Source_member_holes;;
open Source_nest_records;;
let SOURCE_POS_AMBIENT_TYPED_INHERITED_ROOT_PREDECESSOR = prove
 (`!r env genEnv evalEnv p cvs find ctx holes ctors rd classes tys tbl generated major S cval phi rootPhi rho prefix
   blocks current g c initial initialBase idx y priorEnv priorVal slot h stack d nf leafDepth leaf roots f field tele majDom walked openDepth openedVars result ty m targetClass indices actualDepth indexReference callFrame candidate values rows dt target forest normalEnv caller prog parentUs parentDs grp base G sigma callerParams X xs.
   ALL(\cv. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0)cvs /\
   source_blockNestCtx p cvs find=INR(ctx,holes) /\
   source_checkBlockClasses r env p(source_ctxParams ctx)ctors=INR(rd,classes) /\
   source_classesNfs r genEnv p tys tbl classes=INR generated /\ MEM major generated /\
   major=source_storedClassMajor g rd c /\ c<LENGTH(source_readClasses rd) /\
   source_lfpLparams current=source_blockLps p /\ LENGTH(source_lfpParams current)=source_bs_nP p /\
   rootPhi=Level_substFn phi(source_blockLps p)(MAP LParam(source_blockLps p)) /\
   initial=source_consValues(MAP(\a. interp S cval evalEnv(source_readAt(LENGTH(source_genPrefix g))a)phi
     (source_consValues prefix rho))(source_ctxParams ctx))initialBase /\
   source_lfpFormerRecords S priorEnv priorVal blocks /\
   source_lfpNames current=source_ctxNames ctx /\ source_ctxNames ctx=source_memberNames p /\
   Env_find priorEnv(source_keyName(source_holeKey h))=NONE /\
   source_posScopedPath ctx stack d nf leafDepth leaf /\ source_posFieldLeaf ctx stack leaf roots /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH stack))leaf /\
   source_hiAt ctx(LENGTH stack)<=d /\
   (!i e. f i=SOME e ==> source_bvarBound e=0) /\
   (!i. i<source_hiAt ctx(LENGTH stack) ==> f i=source_nestHoleImg ctx stack i) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars f nf) /\
   source_targetK53 r genEnv p tys major tele majDom field=INR T /\
   source_stripPis(LENGTH tele)walked=SOME(tele,majDom) /\
   source_openPisAtFvars(LENGTH tele)walked openDepth=SOME(openedVars,result) /\
   source_classLeafAt major majDom /\ getAppFn leaf=EFVar slot ty /\
   SetTheory S /\ source_lfpFormerRecord S current evalEnv cval /\ source_lfpTableShape current /\
   m=source_storedClassMember(APPEND blocks[current])g rd c /\
   source_ihParts g targetClass(LENGTH tele)walked openDepth=SOME(openedVars,indices) /\
   major=source_getDefault(source_genClasses g)targetClass source_defaultMajor /\
   source_partialImages S cval evalEnv phi(source_fieldOpenImages f d openDepth)leafDepth actualDepth indexReference callFrame /\
   source_agreeOff(source_closedHoles leafDepth(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH stack)))indexReference candidate /\
   values=MAP(\a. interp S cval evalEnv(source_readAt actualDepth a)phi callFrame)indices /\
   idx=source_classPoint S(source_storedClassData(APPEND blocks[current])g rd)
    (source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassMember(APPEND blocks[current])g rd)c values /\
   source_ctxFind ctx=Env_find evalEnv /\ base=APPEND(source_ctxParams ctx)holes /\
   source_boundVariables base /\ source_boundVariables(source_posStackVariables ctx prog base) /\
   source_retainedNames(source_lfpFrozenValues current)(source_lfpFrozenEnv current)cval evalEnv /\
   source_posReadback S cval evalEnv phi ctx[]dt target=
    source_lfpFrame S current rootPhi initial(source_lfpCarrier S current rootPhi initial) /\
   source_framedTypeAt S cval evalEnv phi candidate leafDepth leaf /\
   rows=source_posAnnotateForest forest 1 0 /\ ALL(\t. source_posOcc t=[])forest /\
   ALL(source_posNodeFrame r normalEnv ctx)(source_posForest forest) /\
   1<=caller /\ caller<1+LENGTH(source_posForest forest) /\
   prog=source_posAnc(source_posIndexedNode rows caller) /\ stack=source_posGroupStack ctx prog parentUs parentDs grp /\
   source_nestHoleAt ctx stack slot=SOME h /\
   (if slot<source_hiAt ctx(LENGTH prog) then source_posOwnerAt ctx rows caller slot else caller)=0 /\
   source_posAmbientAdmissibleValues S cval evalEnv phi rootPhi ctx base blocks current rows initial dt target caller G sigma /\
   source_lfpFormerRecord S(source_posDatum blocks current rows caller)evalEnv cval /\
   (!name. MEM name(MAP FST grp) ==> MEM name(source_lfpNames(source_posDatum blocks current rows caller))) /\
   c_inTupleSpace(st_core S)
    (source_lfpLevel(source_posDatum blocks current rows caller)(source_posAmbientLevels blocks current rows phi rootPhi caller))
    (source_lfpWidth(source_posDatum blocks current rows caller))
    (source_lfpIndexSpace S(source_posDatum blocks current rows caller)(source_posAmbientLevels blocks current rows phi rootPhi caller)callerParams)X /\
   (!k. k<source_lfpWidth(source_posDatum blocks current rows caller) ==>
    source_teleEq S(source_lfpFrozenValues(source_posDatum blocks current rows caller))
     (source_lfpFrozenEnv(source_posDatum blocks current rows caller))(source_posAmbientLevels blocks current rows phi rootPhi caller)
     callerParams(source_posTrueFrame S cval evalEnv phi ctx rows initial dt target caller)
     (source_lfpIndices(source_posDatum blocks current rows caller)k)) /\
   leafDepth=source_hiAt ctx(LENGTH prog)+LENGTH grp+LENGTH xs /\
   candidate=source_consValues xs(source_consValues(source_lfpGroupValues S(source_posDatum blocks current rows caller)
     (source_posAmbientLevels blocks current rows phi rootPhi caller)callerParams X grp)sigma) /\
   st_mem S y(interp S cval evalEnv(source_readAt leafDepth leaf)phi candidate) ==>
   m<source_lfpWidth current /\ st_mem S idx(source_lfpIndexSpace S current rootPhi initial m) /\
   source_posAmbientCheckedClassTag S cval evalEnv phi rootPhi ctx blocks current rows initial dt target
    (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)
    (source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S cval evalEnv phi rho prefix g rd)
    (source_storedClassMember(APPEND blocks[current])g rd)r genEnv p tys(source_storedClassMajor g rd)
    0 m idx y(c_unionTagged(st_core S)c idx y) /\ G 0 m idx y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(source_root_hole_target_at_spec SOURCE_POS_GROUP_ROOT_HOLE_LOOKUP
   ["env",`normalEnv:kenv`;"b",`caller:num`;"us",`parentUs:klevel list`;"ds",`parentDs:kexpr list`]) THEN
  REWRITE_TAC[GSYM(ASSUME `stack=source_posGroupStack ctx prog parentUs parentDs(grp:(kname#kexpr)list)`)] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(source_root_hole_target_at_spec SOURCE_BLOCK_AMBIENT_HOLE_ROOT_CHECKED_TAG["evalEnv",`evalEnv:kenv`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `m=source_lfpMember current(source_keyName(source_holeKey h))` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `m=source_storedClassMember(APPEND blocks[current])g rd c`;SOURCE_STORED_CLASS_MEMBER;
     ASSUME `source_storedClassData(APPEND blocks[current])g rd c=current`;
     GSYM(ASSUME `major=source_storedClassMajor g rd c`);ASSUME `source_majorInd major=source_keyName(source_holeKey h)`];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpFormerSyntax current evalEnv /\ source_lfpWidth current=source_lfpMembers current` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_lfpFormerRecord S current evalEnv cval`) THEN REWRITE_TAC[SOURCE_LFP_FORMER_RECORD] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`current:source_lfp_datum`;`rootPhi:kname->num`;`ctx:source_nest_ctx`;
   `initial:num->V`;`\i:num. st_empty S`;`slot:num`;`h:source_nest_hole`]SOURCE_POS_ROOT_HOLE_VALUE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[GSYM(ASSUME `m=source_lfpMember current(source_keyName(source_holeKey h))`)] THEN
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(K ALL_TAC))] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`genEnv:kenv`;`p:source_block_shape`;`source_ctxParams ctx`;
    `ctors:((constant_val#num)list)list`;`rd:source_class_read`;`classes:source_target_major list`;`tys:kexpr list`;
    `tbl:source_nest_ctor_nf list`;`generated:source_target_major list`;`major:source_target_major`]SOURCE_BLOCK_GENERATED_OWN_PREFIX) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`p:source_block_shape`;`cvs:constant_val list`;`find:kname->constant_info option`;`ctx:source_nest_ctx`;`holes:kexpr list`]
    SOURCE_BLOCK_SEED_PARAMETER_SHAPE) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  ASSUME_TAC(REWRITE_RULE[ASSUME `source_ctxNumParams ctx=source_bs_nP p`]
   (ASSUME `LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx`)) THEN
  SUBGOAL_THEN `source_majorArgs major=source_ctxParams ctx` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `source_majorArgs major=source_take(source_bs_nP p)(source_ctxParams ctx)`;
     GSYM(ASSUME `LENGTH(source_ctxParams ctx)=source_bs_nP p`)] THEN
    MP_TAC(ISPECL[`source_ctxParams ctx`;`[]:kexpr list`]SOURCE_TAKE_APPEND_PREFIX) THEN REWRITE_TAC[APPEND_NIL];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`stack:source_nest_hole list`;`slot:num`;`h:source_nest_hole`;
   `f:num->kexpr option`;`d:num`;`openDepth:num`]SOURCE_ROOT_FIELD_OPEN_IMAGE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(source_root_hole_target_at_spec SOURCE_POS_K53_HOLE_IH_INDICES_AT
   ["env",`genEnv:kenv`;"phi",`phi:kname->num`;"prog",`stack:source_nest_hole list`;"dt",`openDepth:num`;
    "ys",`openedVars:kexpr list`;"t",`targetClass:num`;"depth",`actualDepth:num`;"target",`callFrame:num->V`;
    "rho",`indexReference:num->V`;"holeName",`source_keyName(source_holeKey h)`;
    "holeLevels",`MAP LParam(source_ctxLps ctx)`;"saved",`source_ctxParams ctx`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
   REWRITE_TAC[ASSUME `source_majorArgs major=source_ctxParams ctx`];
   REWRITE_TAC[GSYM(ASSUME `values=MAP(\a. interp S cval evalEnv(source_readAt actualDepth a)phi callFrame)indices`)] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_ctxParams ctx)=LENGTH(source_lfpParams current)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `LENGTH(source_ctxParams ctx)=source_bs_nP p`;
     ASSUME `LENGTH(source_lfpParams current)=source_bs_nP p`];ALL_TAC] THEN
  SUBGOAL_THEN `?rootName. rootName=source_keyName(source_holeKey h)` (X_CHOOSE_TAC `rootName:kname`) THENL
   [EXISTS_TAC `source_keyName(source_holeKey h)` THEN REFL_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`current:source_lfp_datum`;`ctx:source_nest_ctx`;`slot:num`;`h:source_nest_hole`;`m:num`;`rootName:kname`]
   SOURCE_POS_ROOT_SELECTED_METADATA) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
   REWRITE_TAC[ASSUME `rootName=source_keyName(source_holeKey h)`] THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `?rootcv rootcaps. source_lfpFormerEntry current evalEnv m rootName rootcv rootcaps`
   (X_CHOOSE_THEN `rootcv:constant_val`(X_CHOOSE_TAC `rootcaps:ind_caps`)) THENL
   [MP_TAC(REWRITE_RULE[SOURCE_LFP_FORMER_SYNTAX](ASSUME `source_lfpFormerSyntax current evalEnv`)) THEN
    DISCH_THEN(MP_TAC o SPECL[`m:num`;`rootName:kname`]) THEN
    REWRITE_TAC[ASSUME `source_lfpNames current=source_ctxNames ctx`] THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `source_posAncestor rows caller=prog` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_POS_ANCESTOR;GSYM(ASSUME `prog=source_posAnc(source_posIndexedNode rows caller)`)] THEN
    SUBGOAL_THEN `~(caller=0)` ASSUME_TAC THENL [MP_TAC(ASSUME `1<=caller`) THEN MESON_TAC[LE_1];ASM_REWRITE_TAC[]];ALL_TAC] THEN
  MP_TAC(ASSUME `source_posAmbientAdmissibleValues S cval evalEnv phi rootPhi ctx base blocks current rows initial dt target caller G sigma`) THEN
  REWRITE_TAC[SOURCE_POS_AMBIENT_ADMISSIBLE_VALUES;ASSUME `source_posAncestor rows caller=prog`;
   ASSUME `base=APPEND(source_ctxParams ctx)holes`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(K ALL_TAC))) THEN
  SUBGOAL_THEN `source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   source_boundVariables(source_posStackVariables ctx prog(APPEND(source_ctxParams ctx)holes))` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME `base=APPEND(source_ctxParams ctx)holes`)] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`p:source_block_shape`;`cvs:constant_val list`;`find:kname->constant_info option`;`ctx:source_nest_ctx`;`holes:kexpr list`]
    SOURCE_BLOCK_CONTEXT_GEOMETRY) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `source_nestHoles ctx=SOME holes` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_blockNestCtx p cvs find=INR(ctx,holes)`) THEN REWRITE_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. source_fvarRange a<=source_hiAt ctx(LENGTH(prog:source_nest_hole list)) /\ source_bvarBound a=0)(source_ctxParams ctx)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`p:source_block_shape`;`cvs:constant_val list`;`find:kname->constant_info option`;`ctx:source_nest_ctx`;`holes:kexpr list`]
     SOURCE_BLOCK_NEST_PARAMETER_BOUNDS) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    REWRITE_TAC[GSYM(ASSUME `source_ctxNumParams ctx=source_bs_nP p`)] THEN MATCH_MP_TAC MONO_ALL THEN
    X_GEN_TAC `a:kexpr` THEN REWRITE_TAC[SOURCE_HI_AT] THEN MESON_TAC[LE_TRANS;LE_ADD];ALL_TAC] THEN
  MP_TAC(source_root_hole_target_at_spec SOURCE_POS_AMBIENT_ROOT_PARAMETERS
   ["D",`current:source_lfp_datum`;"env",`evalEnv:kenv`;"phi",`phi:kname->num`;
    "values",`MAP(\a. interp S cval evalEnv(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))(source_ctxParams ctx)`;
    "base",`initialBase:num->V`;"X",`source_lfpCarrier S current rootPhi initial`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
   REWRITE_TAC[LENGTH_MAP] THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `cv_lparams rootcv=source_lfpLparams current` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_LEVEL_PARAMS_LOOKUP THEN
    MAP_EVERY EXISTS_TAC[`evalEnv:kenv`;`m:num`;`rootName:kname`;`rootcaps:ind_caps`] THEN
    CONJ_TAC THENL
     [MP_TAC(ASSUME `source_lfpFormerRecord S current evalEnv cval`) THEN REWRITE_TAC[SOURCE_LFP_FORMER_RECORD] THEN MESON_TAC[];
      CONJ_TAC THENL
       [REWRITE_TAC[ASSUME `source_lfpNames current=source_ctxNames ctx`] THEN FIRST_ASSUM ACCEPT_TAC;
        MP_TAC(ASSUME `source_lfpFormerEntry current evalEnv m rootName rootcv rootcaps`) THEN
        REWRITE_TAC[SOURCE_LFP_FORMER_ENTRY] THEN MESON_TAC[]]];ALL_TAC] THEN
  SUBGOAL_THEN `rootPhi=Level_substFn phi(source_lfpLparams current)(MAP LParam(source_lfpLparams current))` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `source_lfpLparams current=source_blockLps p`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(source_root_hole_target_at_spec SOURCE_POS_AMBIENT_GRADED_ROOT_STACK_INDICES
   ["D",`current:source_lfp_datum`;"env",`evalEnv:kenv`;"phi",`phi:kname->num`;"name",`rootName:kname`;
    "cv",`rootcv:constant_val`;"caps",`rootcaps:ind_caps`;"depth",`leafDepth:num`;"leafTy",`ty:kexpr`;
    "us",`MAP LParam(source_ctxLps ctx)`;"holeBase",`source_ctxNumParams ctx`;
    "xs",`APPEND(source_lfpGroupValues S(source_posDatum blocks current rows caller)
      (source_posAmbientLevels blocks current rows phi rootPhi caller)callerParams X grp)(xs:V list)`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(REWRITE_TAC[ASSUME `rootName=source_keyName(source_holeKey h)`] THEN FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(REWRITE_TAC[GSYM(ASSUME `h=SourceNestHole(SourceNestKey rootName(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx))(source_ctxNumParams ctx)`)] THEN FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(REWRITE_TAC[ASSUME `MAP(\a. interp S cval evalEnv(source_readAt dt a)phi target)(source_ctxParams ctx)=
      MAP(\a. interp S cval evalEnv(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))(source_ctxParams ctx)`] THEN FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[LENGTH_APPEND;SOURCE_LFP_GROUP_VALUES_LENGTH;SOURCE_CONS_VALUES_APPEND;ADD_ASSOC] THEN
    FIRST_ASSUM(fun th->ACCEPT_TAC(REWRITE_RULE[ADD_ASSOC]th));DISCH_TAC] THEN
  MP_TAC(source_root_hole_target_at_spec SOURCE_CHECKED_CLASS_TAG_POINT
   ["count",`LENGTH(source_readClasses rd)`;
    "data",`source_storedClassData(APPEND blocks[current])g rd`;"levels",`source_storedClassLevels(APPEND blocks[current])g rd phi`;
    "params",`source_storedClassParams S cval evalEnv phi rho prefix g rd`;"member",`source_storedClassMember(APPEND blocks[current])g rd`;
    "env",`genEnv:kenv`;"prog",`[]:source_nest_hole list`;"us",`MAP LParam(source_ctxLps ctx)`;"ds",`source_ctxParams ctx`;
    "majors",`source_storedClassMajor g rd`;"D",`current:source_lfp_datum`;"phi",`rootPhi:kname->num`;"frame",`initial:num->V`]) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[ASSUME `m=source_storedClassMember(APPEND blocks[current])g rd c`] THEN FIRST_ASSUM ACCEPT_TAC];DISCH_TAC] THEN
  SUBGOAL_THEN `idx=source_tupW S(source_lfpIndexLevel current rootPhi m)values` ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `source_classPoint S(source_storedClassData(APPEND blocks[current])g rd)
      (source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassMember(APPEND blocks[current])g rd)c values` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `~(caller=0) /\ ~(0=caller)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `1<=caller`) THEN MESON_TAC[LE_1];ALL_TAC] THEN
  ASSUME_TAC(SYM(ASSUME `(if slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list)) then
   source_posOwnerAt ctx (rows:(source_pos_tree#num#num)list) caller slot else caller)=0`)) THEN
  MP_TAC(source_root_hole_target_at_spec SOURCE_POS_AMBIENT_GROUP_HOLE_DESCENT
   ["env",`evalEnv:kenv`;"phi",`phi:kname->num`;"b",`caller:num`;"us",`parentUs:klevel list`;
    "ds",`parentDs:kexpr list`;"params",`callerParams:num->V`;"owner",`0`;"d",`leafDepth:num`;"indices",`values:V list`]) THEN
  REWRITE_TAC[SOURCE_POS_DATUM;SOURCE_POS_AMBIENT_LEVELS;SOURCE_POS_TRUE_FRAME;
    GSYM(ASSUME `stack=source_posGroupStack ctx prog parentUs parentDs(grp:(kname#kexpr)list)`)] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
   FIRST_ASSUM(fun th->ACCEPT_TAC(REWRITE_RULE[SOURCE_POS_DATUM;SOURCE_POS_AMBIENT_LEVELS;SOURCE_POS_TRUE_FRAME]th));
   REWRITE_TAC[LET_DEF;LET_END_DEF;ASSUME `~(0=caller)`;
    GSYM(ASSUME `idx=source_tupW S(source_lfpIndexLevel current rootPhi m)values`)] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `m<source_lfpWidth current` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `source_lfpWidth current=source_lfpMembers current`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S idx(source_lfpIndexSpace S current rootPhi initial m)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `idx=source_tupW S(source_lfpIndexLevel current rootPhi m)values`] THEN
    MATCH_MP_TAC SOURCE_LFP_FITTED_INDEX_MEMBER THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[SOURCE_POS_AMBIENT_CHECKED_CLASS_TAG_ROOT;
   ASSUME `m=source_storedClassMember(APPEND blocks[current])g rd c`] THEN FIRST_ASSUM ACCEPT_TAC);;
let source_positivity_ambient_inherited_root_theorems=["SOURCE_POS_AMBIENT_TYPED_INHERITED_ROOT_PREDECESSOR",SOURCE_POS_AMBIENT_TYPED_INHERITED_ROOT_PREDECESSOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY AMBIENT INHERITED ROOT VERIFIED] %s\n%!" name)source_positivity_ambient_inherited_root_theorems;;
