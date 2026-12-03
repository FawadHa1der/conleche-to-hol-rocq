(* The actual nonroot leaf dispatches to its own group, an inherited root,
   an inherited nonroot owner or a strictly deeper named occurrence. All
   owner/member/context witnesses come from the accepted finite forest. *)
open Con_leche;;
open Source_positivity_ambient_inherited_root;;
open Source_positivity_ambient_supported_nonroot;;
open Source_positivity_ambient_supported_named;;
open Source_positivity_ambient_owner_metadata;;
open Source_positivity_ambient_fixed_telescope;;
open Source_positivity_ambient_nonroot_relation;;
open Source_positivity_ambient_values;;
open Source_positivity_admissible_values;;
open Source_positivity_selected_datum;;
open Source_positivity_expansion_indexed_context;;
open Source_positivity_group_root_lookup;;
open Source_positivity_field_leaf;;
open Source_positivity_hole_members;;
open Source_positivity_k53_key_names;;
open Source_positivity_bound_certificate;;
open Source_positivity_instantiated_certificate;;
open Source_positivity_certified_forest;;
open Source_positivity_certified_support;;
open Source_stored_lfp_state;;
open Source_generated_stored_maps;;
open Source_parameter_key_context;;
open Source_recursive_occurrence_slots;;
let source_nonroot_field_spec th bindings =
 ISPECL(List.map(fun v->try List.assoc(fst(dest_var v))bindings with Not_found->v)
  (fst(strip_forall(concl th))))th;;
let source_nonroot_field_accept goal =
 try (FIRST_ASSUM ACCEPT_TAC)goal with Failure msg ->
  Printf.printf "[NONROOT FIELD UNMATCHED] %s\n%!" msg;
  print_term(snd goal);print_newline();
  (if aconv(snd goal)`m<source_lfpWidth current` then
   List.iter(fun(_,th)->if can(find_term(fun tm->is_const tm && fst(dest_const tm)="source_lfpWidth"))(concl th)
    then (Printf.printf "[NONROOT WIDTH FACT]\n%!";print_term(concl th);print_newline()))(fst goal));
  raise(Failure msg);;
let source_nonroot_field_bind v tm =
 SUBGOAL_THEN(mk_exists(v,mk_eq(v,tm)))(X_CHOOSE_TAC v) THENL
  [EXISTS_TAC tm THEN REFL_TAC;ALL_TAC];;
let SOURCE_POS_AMBIENT_NONROOT_FIELD_PREDECESSOR = prove
 (`!S evalEnv cval phi rootPhi mode blocks current ctx tbl base roots rows initial dt target X G
   rho candidate ys hi leaf m value d nf f openDepth field tele majDom walked openedVars result p cvs pfvs extra g classRead c major targetClass indices actualDepth callFrame prefix baseRho generatedValues indexReference idx next genEnv checkedCtors checkedMajors checkedTable delta priorEnv priorVal holes initialBase b t D sigma prog parentUs ds grp psi params stack.
   source_blockNestCtx p cvs(Env_find evalEnv)=INR(ctx,holes) /\
   ALL(\cv. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0)cvs /\
   pfvs=source_ctxParams ctx /\ source_ctxNames ctx=source_memberNames p /\
   source_lfpLparams current=source_blockLps p /\ LENGTH(source_lfpParams current)=source_bs_nP p /\
   rootPhi=Level_substFn phi(source_blockLps p)(MAP LParam(source_blockLps p)) /\
   initial=source_consValues(MAP(\a. interp S cval evalEnv(source_readAt(LENGTH(source_genPrefix g))a)phi
     (source_consValues prefix baseRho))(source_ctxParams ctx))initialBase /\
   source_lfpFormerRecords S priorEnv priorVal blocks /\
   ALL(\name. Env_find priorEnv name=NONE)(source_ctxNames ctx) /\
   MEM major(source_genClasses g) /\ c<LENGTH(source_readClasses classRead) /\
   m=source_storedClassMember(APPEND blocks[current])g classRead c /\
   LENGTH(source_majorArgs major)=LENGTH(source_lfpParams(source_storedClassData(APPEND blocks[current])g classRead c)) /\
   GradedTransfer S cval evalEnv next genEnv /\ source_retainedNames cval evalEnv next genEnv /\
   GradedEnvModel S genEnv next /\ source_callsSound S next genEnv phi(source_core mode) /\
   ALL(\cv. cv_lparams cv=source_blockLps p /\ source_closedWithParams(source_blockLps p)(cv_type cv) /\
    ?caps. Env_find genEnv(cv_name cv)=SOME(CIIndAll cv caps))cvs /\
   ALL(source_resolved evalEnv)(source_ctxNames ctx) /\ ALL(source_constsResolve evalEnv)(source_ctxParams ctx) /\
   source_posForestSupport evalEnv ctx roots /\
   source_bs_nP p=LENGTH pfvs /\ source_checkBlockClasses(source_core mode)evalEnv p pfvs checkedCtors=INR(classRead,checkedMajors) /\
   source_classesNfs(source_core mode)genEnv p(MAP cv_type cvs)checkedTable checkedMajors=INR(source_genClasses g) /\
   LENGTH(source_genPrefix g)=LENGTH pfvs+delta /\
   GSat S cval evalEnv(source_variableContext pfvs)phi(source_dropFrame delta(source_consValues prefix baseRho)) /\
   SetTheory S /\ GradedEnvModel S evalEnv cval /\ source_envScoped evalEnv /\
   (!k. source_callsSound S cval evalEnv phi(source_pureKnot mode k)) /\
   source_lfpFormerRecords S evalEnv cval(APPEND blocks[current]) /\
   source_lfpStoredRecords S evalEnv cval blocks /\ source_posExpansionScope evalEnv blocks(source_ctxNames ctx) /\
   source_lfpCtorReturnGuardCoverage evalEnv blocks /\
   source_lfpConstructorCoverage S evalEnv blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpNameCoverage evalEnv cval blocks /\ source_lfpCtorSyntaxCoverage evalEnv blocks /\ source_lfpCtorResultCoverage evalEnv blocks /\
   source_ctxFind ctx=Env_find evalEnv /\ source_lfpNames current=source_ctxNames ctx /\ LENGTH base=source_hiAt ctx 0 /\
   source_posBoundCertifiedForest(source_core mode)evalEnv ctx tbl base roots /\
   ALL(source_posLeafKey ctx)(source_posForest roots) /\
   rows=source_posAnnotateForest roots 1 0 /\
   source_lfpTableShape current /\ source_lfpWidth current=source_lfpMembers current /\
   source_posReadback S cval evalEnv phi ctx[]dt target=
    source_lfpFrame S current rootPhi initial(source_lfpCarrier S current rootPhi initial) /\
   base=APPEND(source_ctxParams ctx)holes /\ source_boundVariables base /\
   source_retainedNames(source_lfpFrozenValues current)(source_lfpFrozenEnv current)cval evalEnv /\
   1<=b /\ b<1+LENGTH(source_posForest roots) /\ t=source_posIndexedNode rows b /\
   D=source_posDatum blocks current rows b /\ prog=source_posAnc t /\
   parentUs=source_keyLevels(source_posKey t) /\ ds=source_keyArgs(source_posKey t) /\ grp=source_posGroup t /\
   psi=source_posLevels blocks current rows phi b /\
   params=source_groupKeyFrame S cval evalEnv phi(source_hiAt ctx(LENGTH prog))ds sigma /\
   source_posAmbientAdmissibleValues S cval evalEnv phi rootPhi ctx base blocks current rows initial dt target b G sigma /\
   c_inTupleSpace(st_core S)(source_lfpLevel D psi)(source_lfpWidth D)(source_lfpIndexSpace S D psi params)X /\
   rho=source_consValues(source_lfpGroupValues S D psi params X grp)sigma /\ candidate=source_consValues ys rho /\
   hi=source_hiAt ctx(LENGTH prog)+LENGTH grp /\ stack=source_posGroupStack ctx prog parentUs ds grp /\
   source_framedTypeAt S cval evalEnv phi candidate(hi+LENGTH(ys:V list))leaf /\
   st_mem S value(interp S cval evalEnv(source_readAt(hi+LENGTH(ys:V list))leaf)phi candidate) /\
   source_posFieldLeaf ctx stack leaf(source_posKids t) /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(stack:source_nest_hole list)))leaf /\
   GSat S cval evalEnv(source_variableContext base)phi(source_posReadback S cval evalEnv phi ctx[]dt target) /\
   source_posScopedPath ctx stack d nf(hi+LENGTH ys)leaf /\
   source_hiAt ctx(LENGTH(stack:source_nest_hole list))<=d /\
   (!i h. f i=SOME h ==> source_bvarBound h=0) /\
   (!i. i<source_hiAt ctx(LENGTH(stack:source_nest_hole list)) ==> f i=source_nestHoleImg ctx stack i) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars f nf) /\
   source_targetK53(source_core mode)genEnv p(MAP cv_type cvs)major tele majDom field=INR T /\
   source_stripPis(LENGTH tele)walked=SOME(tele,majDom) /\
   source_openPisAtFvars(LENGTH tele)walked openDepth=SOME(openedVars,result) /\ source_classLeafAt major majDom /\
   source_ihParts g targetClass(LENGTH tele)walked openDepth=SOME(openedVars,indices) /\
   major=source_getDefault(source_genClasses g)targetClass source_defaultMajor /\
   source_partialImages S cval evalEnv phi(source_fieldOpenImages f d openDepth)(hi+LENGTH ys)actualDepth indexReference callFrame /\
   source_agreeOff(source_closedHoles(hi+LENGTH ys)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(stack:source_nest_hole list))))indexReference candidate /\
   source_callsSound S cval evalEnv phi(source_core mode) /\ source_boundVariables pfvs /\
   GSat S cval evalEnv(source_variableContext pfvs)phi(source_dropFrame extra callFrame) /\
   source_memberNames p=MAP cv_name cvs /\
   ALL(\cv. cv_lparams cv=source_blockLps p /\ source_closedWithParams(source_blockLps p)(cv_type cv) /\
     ?caps. Env_find evalEnv(cv_name cv)=SOME(CIIndAll cv caps))cvs /\
   source_generationReady g /\ major=source_storedClassMajor g classRead c /\ source_majorOpeners major=pfvs /\
   ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=source_ctxNumParams ctx)(source_ctxParams ctx) /\
   source_ctxNumParams ctx<=dt /\ dt=LENGTH(source_genPrefix g) /\ target=source_consValues prefix baseRho /\
   callFrame=source_consValues generatedValues target /\ actualDepth=dt+LENGTH generatedValues /\ actualDepth=LENGTH pfvs+extra /\
   idx=source_classPoint S(source_storedClassData(APPEND blocks[current])g classRead)
    (source_storedClassLevels(APPEND blocks[current])g classRead phi)(source_storedClassMember(APPEND blocks[current])g classRead)c
    (MAP(\a. interp S cval evalEnv(source_readAt actualDepth a)phi callFrame)indices) /\
   st_mem S(c_unionTagged(st_core S)c idx value)(source_fittedClassUnion S(LENGTH(source_readClasses classRead))
    (source_storedClassData(APPEND blocks[current])g classRead)(source_storedClassLevels(APPEND blocks[current])g classRead phi)
    (source_storedClassParams S cval evalEnv phi baseRho prefix g classRead)(source_storedClassMember(APPEND blocks[current])g classRead)) ==>
   ?owner.
    owner<1+LENGTH(source_posForest roots) /\
    m<source_lfpWidth(source_posDatum blocks current rows owner) /\
    st_mem S idx(source_lfpIndexSpace S(source_posDatum blocks current rows owner)
     (source_posAmbientLevels blocks current rows phi rootPhi owner)
     (source_posTrueFrame S cval evalEnv phi ctx rows initial dt target owner)m) /\
    source_posAmbientCheckedClassTag S cval evalEnv phi rootPhi ctx blocks current rows initial dt target
     (LENGTH(source_readClasses classRead))(source_storedClassData(APPEND blocks[current])g classRead)
     (source_storedClassLevels(APPEND blocks[current])g classRead phi)(source_storedClassParams S cval evalEnv phi baseRho prefix g classRead)
     (source_storedClassMember(APPEND blocks[current])g classRead)(source_core mode)genEnv p(MAP cv_type cvs)
     (source_storedClassMajor g classRead)owner m idx value(c_unionTagged(st_core S)c idx value) /\
    ((owner=b /\ st_mem S value(st_app S(X m)idx)) \/ G owner m idx value \/
     (source_posDepth roots rows b<source_posDepth roots rows owner /\
      ?frame. source_posAmbientNodeAdmissible S cval evalEnv phi rootPhi ctx base blocks current rows initial dt target owner
       (c_nestAddOwn(st_core S)G b(source_lfpWidth D)
        (source_lfpIndexSpace S D psi(source_posTrueFrame S cval evalEnv phi ctx rows initial dt target b))X)frame /\
      st_mem S value(st_app S(source_lfpCarrier S(source_posDatum blocks current rows owner)
       (source_posAmbientLevels blocks current rows phi rootPhi owner)frame m)idx)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(b=0)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `1<=b`) THEN REWRITE_TAC[LE_1];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpFormerRecord S current evalEnv cval` ASSUME_TAC THENL
   [MP_TAC(SPEC `current:source_lfp_datum`(REWRITE_RULE[SOURCE_LFP_FORMER_RECORDS]
     (ASSUME `source_lfpFormerRecords S evalEnv cval(APPEND blocks[current])`))) THEN
    REWRITE_TAC[MEM_APPEND;MEM] THEN SIMP_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\t. source_posOcc t=[])roots /\
   ALL(source_posNodeFrame(source_core mode)evalEnv ctx)(source_posForest roots)` STRIP_ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[SOURCE_POS_BOUND_CERTIFIED_FOREST;SOURCE_POS_INST_CERTIFIED_FOREST;SOURCE_POS_CERTIFIED_FOREST]
     (ASSUME `source_posBoundCertifiedForest(source_core mode)evalEnv ctx tbl base roots`)) THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_posPositiveContainerKey ctx)(source_posForest roots)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_posForestSupport evalEnv ctx roots`) THEN REWRITE_TAC[SOURCE_POS_FOREST_SUPPORT] THEN SIMP_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. source_bvarBound a=0)(source_ctxParams ctx)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=source_ctxNumParams ctx)(source_ctxParams ctx)`) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(source_nonroot_field_spec SOURCE_POS_EXPANSION_INDEXED_CONTEXT ["env",`evalEnv:kenv`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_nonroot_field_accept;STRIP_TAC] THEN
  SUBGOAL_THEN `!name. MEM name(MAP FST(grp:(kname#kexpr)list)) ==> MEM name(source_lfpNames D)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `grp=source_posGroup t`] THEN
    MP_TAC(ASSUME `!name. MEM name(MAP FST(source_posGroup t)) <=> MEM name(source_lfpNames D)`) THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_boundVariables(source_posStackVariables ctx prog base)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_lfpKeyContextAt S D evalEnv cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
     (source_hiAt ctx(LENGTH(source_posAnc t)))(source_posStackVariables ctx(source_posAnc t)base)
     (source_posReadback S cval evalEnv phi ctx(source_posAnc t)dt target)`) THEN
    REWRITE_TAC[SOURCE_LFP_KEY_CONTEXT_AT;GSYM(ASSUME `prog=source_posAnc t`)] THEN SIMP_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_posAmbientNodeAdmissible S cval evalEnv phi rootPhi ctx base blocks current rows initial dt target b G params` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_POS_AMBIENT_NODE_ADMISSIBLE;ASSUME `~(b=0)`] THEN EXISTS_TAC `sigma:num->V` THEN
    CONJ_TAC THENL [source_nonroot_field_accept;
     REWRITE_TAC[SOURCE_POS_ANCESTOR;ASSUME `~(b=0)`;GSYM(ASSUME `t=source_posIndexedNode rows b`);
      GSYM(ASSUME `prog=source_posAnc t`);GSYM(ASSUME `ds=source_keyArgs(source_posKey t)`)] THEN source_nonroot_field_accept];ALL_TAC] THEN
  MP_TAC(source_nonroot_field_spec SOURCE_POS_AMBIENT_FIXED_TELESCOPE
   ["env",`evalEnv:kenv`;"params",`initial:num->V`;"rho",`params:num->V`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_nonroot_field_accept;
   SIMP_TAC[SOURCE_POS_AMBIENT_LEVELS_NONROOT;ASSUME `~(b=0)`] THEN
   REWRITE_TAC[GSYM(ASSUME `D=source_posDatum blocks current rows b`);GSYM(ASSUME `psi=source_posLevels blocks current rows phi b`)] THEN DISCH_TAC] THEN
  MP_TAC(REWRITE_RULE[SOURCE_POS_FIELD_LEAF](ASSUME `source_posFieldLeaf ctx stack leaf(source_posKids t)`)) THEN
  REWRITE_TAC[ASSUME `source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(stack:source_nest_hole list)))leaf`] THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `slot:num`(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `h:source_nest_hole` STRIP_ASSUME_TAC)))
   (X_CHOOSE_THEN `n:kname`(X_CHOOSE_THEN `us:klevel list`(X_CHOOSE_THEN `np:num`
    (X_CHOOSE_THEN `cs:(constant_val#num)list`(X_CHOOSE_THEN `ni:num`(X_CHOOSE_THEN `ty:kexpr`
     (X_CHOOSE_THEN `u:source_pos_tree` STRIP_ASSUME_TAC)))))))) THENL
   [source_nonroot_field_bind `owner:num`
     `if slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list)) then source_posOwnerAt ctx rows b slot else b` THEN
    ASM_CASES_TAC `owner=0` THENL
     [MP_TAC(REWRITE_RULE[GSYM(ASSUME `t=source_posIndexedNode rows b`);
       GSYM(ASSUME `stack=source_posGroupStack ctx prog parentUs ds(grp:(kname#kexpr)list)`);
       GSYM(ASSUME `owner=(if slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list)) then source_posOwnerAt ctx rows b slot else b)`)]
       (source_nonroot_field_spec SOURCE_POS_GROUP_ROOT_HOLE_LOOKUP
        ["forest",`roots:source_pos_tree list`;"r",`source_core mode`;"env",`evalEnv:kenv`;
         "us",`parentUs:klevel list`])) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_nonroot_field_accept;DISCH_TAC] THEN
      SUBGOAL_THEN `slot<source_hiAt ctx 0` ASSUME_TAC THENL
       [MP_TAC(SPECL[`ctx:source_nest_ctx`;`[]:source_nest_hole list`;`slot:num`;`h:source_nest_hole`]SOURCE_NEST_HOLE_RANGE) THEN
        REWRITE_TAC[LENGTH] THEN ANTS_TAC THENL [source_nonroot_field_accept;SIMP_TAC[]];ALL_TAC] THEN
      SUBGOAL_THEN `MEM(source_keyName(source_holeKey h))(source_ctxNames ctx)` ASSUME_TAC THENL
       [MATCH_MP_TAC(SPECL[`ctx:source_nest_ctx`;`[]:source_nest_hole list`;`slot:num`;`h:source_nest_hole`]SOURCE_NEST_ROOT_MEMBER) THEN
        CONJ_TAC THEN source_nonroot_field_accept;ALL_TAC] THEN
      SUBGOAL_THEN `Env_find priorEnv(source_keyName(source_holeKey h))=NONE` ASSUME_TAC THENL
       [MP_TAC(REWRITE_RULE[GSYM ALL_MEM](ASSUME `ALL(\name. Env_find priorEnv name=NONE)(source_ctxNames ctx)`)) THEN
        DISCH_THEN(MP_TAC o SPEC `source_keyName(source_holeKey h)`) THEN
        ANTS_TAC THENL [source_nonroot_field_accept;SIMP_TAC[]];ALL_TAC] THEN
      MP_TAC(REWRITE_RULE[GSYM(ASSUME `t=source_posIndexedNode rows b`);
       GSYM(ASSUME `D=source_posDatum blocks current rows b`);GSYM(ASSUME `psi=source_posLevels blocks current rows phi b`);
       GSYM(ASSUME `rho=source_consValues(source_lfpGroupValues S D psi params X grp)sigma`);
       GSYM(ASSUME `candidate=source_consValues ys rho`);
       GSYM(ASSUME `owner=(if slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list)) then source_posOwnerAt ctx rows b slot else b)`)]
       (SIMP_RULE[SOURCE_POS_AMBIENT_LEVELS_NONROOT;ASSUME `~(b=0)`]
        (source_nonroot_field_spec SOURCE_POS_AMBIENT_TYPED_INHERITED_ROOT_PREDECESSOR
         ["r",`source_core mode`;"env",`evalEnv:kenv`;"find",`Env_find evalEnv`;
          "ctors",`checkedCtors:((constant_val#num)list)list`;"rd",`classRead:source_class_read`;
          "classes",`checkedMajors:source_target_major list`;"tys",`MAP cv_type(cvs:constant_val list)`;
          "tbl",`checkedTable:source_nest_ctor_nf list`;"generated",`source_genClasses g`;
          "rho",`baseRho:num->V`;"y",`value:V`;"roots",`source_posKids t`;"forest",`roots:source_pos_tree list`;
          "normalEnv",`evalEnv:kenv`;"caller",`b:num`;"parentDs",`ds:kexpr list`;"callerParams",`params:num->V`;
          "leafDepth",`hi+LENGTH(ys:V list)`;"xs",`ys:V list`;
          "values",`MAP(\a. interp S cval evalEnv(source_readAt actualDepth a)phi callFrame)indices`]))) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST[source_nonroot_field_accept;REFL_TAC;
         REWRITE_TAC[GSYM(ASSUME `pfvs=source_ctxParams ctx`)] THEN source_nonroot_field_accept;
         REWRITE_TAC[ASSUME `hi=source_hiAt ctx(LENGTH(prog:source_nest_hole list))+LENGTH(grp:(kname#kexpr)list)`;ADD_ASSOC] THEN REFL_TAC];
        STRIP_TAC] THEN
      EXISTS_TAC `0` THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[ONE;ADD_CLAUSES;LT_0];
        REWRITE_TAC[SOURCE_POS_DATUM] THEN source_nonroot_field_accept;
        REWRITE_TAC[SOURCE_POS_DATUM;SOURCE_POS_AMBIENT_LEVELS;SOURCE_POS_TRUE_FRAME] THEN source_nonroot_field_accept;
        source_nonroot_field_accept;
        DISJ2_TAC THEN DISJ1_TAC THEN source_nonroot_field_accept];
      MAP_EVERY (fun(v,tm)->source_nonroot_field_bind v tm)
       [`ownerNode:source_pos_tree`,`source_posIndexedNode rows owner`;
        `N:source_lfp_datum`,`source_posDatum blocks current rows owner`;
        `n:kname`,`source_keyName(source_holeKey h)`;
        `ownerProg:source_nest_hole list`,`source_posAnc ownerNode`;
        `ls:klevel list`,`source_keyLevels(source_posKey ownerNode)`;
        `ownerDs:kexpr list`,`source_keyArgs(source_posKey ownerNode)`;
        `ownerHi:num`,`source_hiAt ctx(LENGTH(ownerProg:source_nest_hole list))`;
        `reference:num->V`,`source_posReadback S cval evalEnv phi ctx ownerProg dt target`] THEN
      MP_TAC(source_nonroot_field_spec SOURCE_POS_AMBIENT_OWNER_METADATA
       ["callerProg",`prog:source_nest_hole list`;"callerUs",`parentUs:klevel list`;"callerDs",`ds:kexpr list`;
        "node",`ownerNode:source_pos_tree`;"D",`N:source_lfp_datum`;"ds",`ownerDs:kexpr list`;"hi",`ownerHi:num`;
        "leafDepth",`hi+LENGTH(ys:V list)`]) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_nonroot_field_accept;
       DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
      SUBGOAL_THEN `?cv caps. source_lfpFormerEntry N evalEnv m n cv caps`
       (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THENL
       [source_nonroot_field_accept;ALL_TAC] THEN
      SUBGOAL_THEN `MEM (N:source_lfp_datum)(APPEND blocks[current])` ASSUME_TAC THENL
       [REWRITE_TAC[MEM_APPEND] THEN DISJ1_TAC THEN source_nonroot_field_accept;ALL_TAC] THEN
      SUBGOAL_THEN `source_partialImages S cval evalEnv phi(source_nestHoleImg ctx ownerProg)ownerHi
       (LENGTH(pfvs:kexpr list)+extra)reference callFrame` ASSUME_TAC THENL
       [MP_TAC(ASSUME `source_partialImages S cval evalEnv phi(source_nestHoleImg ctx ownerProg)ownerHi actualDepth reference
         (source_consValues generatedValues target)`) THEN
        REWRITE_TAC[ASSUME `actualDepth=LENGTH(pfvs:kexpr list)+extra`;GSYM(ASSUME `callFrame=source_consValues generatedValues target`)];ALL_TAC] THEN
      SUBGOAL_THEN `callFrame=source_consValues generatedValues(source_consValues prefix baseRho)` ASSUME_TAC THENL
       [REWRITE_TAC[GSYM(ASSUME `target=source_consValues prefix baseRho`)] THEN source_nonroot_field_accept;ALL_TAC] THEN
      SUBGOAL_THEN `LENGTH(pfvs:kexpr list)+extra=LENGTH(source_genPrefix g)+LENGTH(generatedValues:V list)` ASSUME_TAC THENL
       [MP_TAC(ASSUME `actualDepth=dt+LENGTH(generatedValues:V list)`) THEN
        MP_TAC(ASSUME `actualDepth=LENGTH(pfvs:kexpr list)+extra`) THEN REWRITE_TAC[ASSUME `dt=LENGTH(source_genPrefix g)`] THEN MESON_TAC[];ALL_TAC] THEN
      MP_TAC(REWRITE_RULE[GSYM(ASSUME `D=source_posDatum blocks current rows b`);
       GSYM(ASSUME `psi=source_posLevels blocks current rows phi b`);
       GSYM(ASSUME `rho=source_consValues(source_lfpGroupValues S D psi params X grp)sigma`);
       GSYM(ASSUME `candidate=source_consValues ys rho`)]
       (source_nonroot_field_spec SOURCE_POS_AMBIENT_SUPPORTED_NONROOT_PREDECESSOR
        ["r",`source_core mode`;"node",`ownerNode:source_pos_tree`;"D",`N:source_lfp_datum`;
         "ds",`ownerDs:kexpr list`;"hi",`ownerHi:num`;"vars",`source_posStackVariables ctx ownerProg base`;
         "rd",`classRead:source_class_read`;"leafDepth",`hi+LENGTH(ys:V list)`;"leafRoots",`source_posKids t`;
         "forest",`roots:source_pos_tree list`;"normalEnv",`evalEnv:kenv`;"caller",`b:num`;
         "callerNode",`t:source_pos_tree`;"callerProg",`prog:source_nest_hole list`;
         "callerUs",`parentUs:klevel list`;"callerDs",`ds:kexpr list`;"callerParams",`params:num->V`;
         "xs",`ys:V list`;"values",`MAP(\a. interp S cval evalEnv(source_readAt actualDepth a)phi callFrame)indices`])) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST[source_nonroot_field_accept;REFL_TAC;
       REWRITE_TAC[ASSUME `hi=source_hiAt ctx(LENGTH(prog:source_nest_hole list))+LENGTH(grp:(kname#kexpr)list)`;ADD_ASSOC] THEN REFL_TAC];
       DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
      EXISTS_TAC `owner:num` THEN REPEAT CONJ_TAC THENL
       [source_nonroot_field_accept;
        source_nonroot_field_accept;
        SIMP_TAC[SOURCE_POS_AMBIENT_LEVELS_NONROOT;ASSUME `~(owner=0)`] THEN source_nonroot_field_accept;
        SIMP_TAC[SOURCE_POS_AMBIENT_CHECKED_CLASS_TAG_NONROOT;ASSUME `~(owner=0)`] THEN source_nonroot_field_accept;
        MP_TAC(ASSUME `(owner=b /\ st_mem S value(st_app S(X m)idx)) \/ G owner m idx value`) THEN MESON_TAC[]]];
    SUBGOAL_THEN `n=source_majorInd major` ASSUME_TAC THENL
     [MP_TAC(source_nonroot_field_spec SOURCE_POS_K53_KEY_NAMES
       ["r",`source_core mode`;"env",`genEnv:kenv`;"tys",`MAP cv_type(cvs:constant_val list)`;
        "prog",`stack:source_nest_hole list`;"roots",`source_posKids t`;"leafDepth",`hi+LENGTH(ys:V list)`;
        "dt",`openDepth:num`;"ys",`openedVars:kexpr list`]) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_nonroot_field_accept;
       DISCH_THEN(CONJUNCTS_THEN2(MP_TAC o SPECL[`n:kname`;`us:klevel list`])(K ALL_TAC))] THEN
      ANTS_TAC THENL [source_nonroot_field_accept;SIMP_TAC[]];ALL_TAC] THEN
    ABBREV_TAC `N=source_storedDatum(APPEND blocks[current])n` THEN
    SUBGOAL_THEN `source_storedClassData(APPEND blocks[current])g classRead c=N` ASSUME_TAC THENL
     [REWRITE_TAC[SOURCE_STORED_CLASS_DATA;GSYM(ASSUME `major=source_storedClassMajor g classRead c`);
       GSYM(ASSUME `n=source_majorInd major`)] THEN source_nonroot_field_accept;ALL_TAC] THEN
    SUBGOAL_THEN `m=source_lfpMember N n` ASSUME_TAC THENL
     [REWRITE_TAC[ASSUME `m=source_storedClassMember(APPEND blocks[current])g classRead c`;
       SOURCE_STORED_CLASS_MEMBER;ASSUME `source_storedClassData(APPEND blocks[current])g classRead c=N`;
       GSYM(ASSUME `major=source_storedClassMajor g classRead c`);GSYM(ASSUME `n=source_majorInd major`)];ALL_TAC] THEN
    SUBGOAL_THEN `LENGTH(source_majorArgs major)=LENGTH(source_lfpParams N)` ASSUME_TAC THENL
     [MP_TAC(ASSUME `LENGTH(source_majorArgs major)=LENGTH(source_lfpParams(source_storedClassData(APPEND blocks[current])g classRead c))`) THEN
      REWRITE_TAC[ASSUME `source_storedClassData(APPEND blocks[current])g classRead c=N`];ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[GSYM(ASSUME `prog=source_posAnc t`);GSYM(ASSUME `ds=source_keyArgs(source_posKey t)`);
     GSYM(ASSUME `psi=source_posLevels blocks current rows phi b`);
     GSYM(ASSUME `params=source_groupKeyFrame S cval evalEnv phi(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))ds sigma`);
     GSYM(ASSUME `stack=source_posGroupStack ctx prog parentUs ds(grp:(kname#kexpr)list)`)]
     (source_nonroot_field_spec SOURCE_POS_AMBIENT_SUPPORTED_NAMED_PREDECESSOR [])) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST[source_nonroot_field_accept;REFL_TAC;CONV_TAC SYM_CONV THEN source_nonroot_field_accept];
      DISCH_THEN(X_CHOOSE_THEN `child:num`(X_CHOOSE_THEN `frame:num->V` STRIP_ASSUME_TAC))] THEN
    SUBGOAL_THEN `~(child=0)` ASSUME_TAC THENL
     [MP_TAC(ASSUME `1<=b`) THEN MP_TAC(ASSUME `b<child`) THEN MESON_TAC[LE_TRANS;LT_IMP_LE;LE_1];ALL_TAC] THEN
    EXISTS_TAC `child:num` THEN REPEAT CONJ_TAC THENL
     [source_nonroot_field_accept;
      source_nonroot_field_accept;
      SIMP_TAC[SOURCE_POS_AMBIENT_LEVELS_NONROOT;ASSUME `~(child=0)`] THEN source_nonroot_field_accept;
      SIMP_TAC[SOURCE_POS_AMBIENT_CHECKED_CLASS_TAG_NONROOT;ASSUME `~(child=0)`] THEN source_nonroot_field_accept;
      DISJ2_TAC THEN DISJ2_TAC THEN CONJ_TAC THENL [source_nonroot_field_accept;
       EXISTS_TAC `frame:num->V` THEN CONJ_TAC THENL [source_nonroot_field_accept;
        SIMP_TAC[SOURCE_POS_AMBIENT_LEVELS_NONROOT;ASSUME `~(child=0)`] THEN source_nonroot_field_accept]]]]);;
let source_positivity_ambient_nonroot_field_predecessor_theorems=[
 "SOURCE_POS_AMBIENT_NONROOT_FIELD_PREDECESSOR",SOURCE_POS_AMBIENT_NONROOT_FIELD_PREDECESSOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY AMBIENT NONROOT FIELD PREDECESSOR VERIFIED] %s\n%!" name)source_positivity_ambient_nonroot_field_predecessor_theorems;;
