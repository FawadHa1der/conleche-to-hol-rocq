(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_positivity_ambient_supported_root_named;;
open Source_anyfuel_prefix;;
open Source_generated_stored_maps;;
open Source_positivity_admissible_values;;
open Source_positivity_ambient_nonroot_relation;;
open Source_positivity_ambient_typed_root;;
open Source_positivity_ambient_values;;
open Source_positivity_field_leaf;;
open Source_positivity_hole_members;;
open Source_positivity_k53_key_names;;
open Source_positivity_selected_datum;;
open Source_recursive_occurrence_slots;;
open Source_stored_lfp_state;;

let SOURCE_ANYFUEL_POS_AMBIENT_ROOT_FIELD_PREDECESSOR = prove
 (`!S evalEnv cval phi rootPhi mode anyFuel blocks current ctx tbl base roots rows initial dt target X G rho candidate ys hi leaf m value d nf f openDepth field tele majDom walked openedVars result p cvs pfvs extra g classRead c major targetClass indices actualDepth callFrame prefix baseRho generatedValues indexReference idx next genEnv checkedCtors checkedMajors checkedTable delta priorEnv priorVal holes initialBase.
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
   GradedEnvModel S genEnv next /\ source_callsSound S next genEnv phi(source_pureKnot mode anyFuel) /\
   ALL(\cv. cv_lparams cv=source_blockLps p /\ source_closedWithParams(source_blockLps p)(cv_type cv) /\
    ?caps. Env_find genEnv(cv_name cv)=SOME(CIIndAll cv caps))cvs /\
   ALL(source_resolved evalEnv)(source_ctxNames ctx) /\ ALL(source_constsResolve evalEnv)(source_ctxParams ctx) /\
   source_posForestSupport evalEnv ctx roots /\
   source_bs_nP p=LENGTH pfvs /\ source_checkBlockClasses(source_pureKnot mode anyFuel)evalEnv p pfvs checkedCtors=INR(classRead,checkedMajors) /\
   source_classesNfs(source_pureKnot mode anyFuel)genEnv p(MAP cv_type cvs)checkedTable checkedMajors=INR(source_genClasses g) /\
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
   source_posBoundCertifiedForest(source_pureKnot mode anyFuel)evalEnv ctx tbl base roots /\
   ALL(source_posLeafKey ctx)(source_posForest roots) /\
   rows=source_posAnnotateForest roots 1 0 /\
   source_lfpTableShape current /\ source_lfpWidth current=source_lfpMembers current /\
   source_posReadback S cval evalEnv phi ctx[]dt target=
    source_lfpFrame S current rootPhi initial(source_lfpCarrier S current rootPhi initial) /\
   GSat S cval evalEnv(source_variableContext base)phi(source_lfpFrame S current rootPhi initial X) /\
   c_inTupleSpace(st_core S)(source_lfpLevel current rootPhi)(source_lfpWidth current)
    (source_lfpIndexSpace S current rootPhi initial)X /\
   rho=source_lfpFrame S current rootPhi initial X /\ candidate=source_consValues ys rho /\ hi=source_hiAt ctx 0 /\
   source_framedTypeAt S cval evalEnv phi candidate(hi+LENGTH(ys:V list))leaf /\
   st_mem S value(interp S cval evalEnv(source_readAt(hi+LENGTH(ys:V list))leaf)phi candidate) /\
   source_posFieldLeaf ctx[] leaf roots /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH([]:source_nest_hole list)))leaf /\
   GSat S cval evalEnv(source_variableContext base)phi(source_posReadback S cval evalEnv phi ctx[]dt target) /\
   source_posScopedPath ctx[] d nf(hi+LENGTH ys)leaf /\
   source_hiAt ctx(LENGTH([]:source_nest_hole list))<=d /\
   (!i h. f i=SOME h ==> source_bvarBound h=0) /\
   (!i. i<source_hiAt ctx(LENGTH([]:source_nest_hole list)) ==> f i=source_nestHoleImg ctx[] i) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars f nf) /\
   source_targetK53(source_pureKnot mode anyFuel)genEnv p(MAP cv_type cvs)major tele majDom field=INR T /\
   source_stripPis(LENGTH tele)walked=SOME(tele,majDom) /\
   source_openPisAtFvars(LENGTH tele)walked openDepth=SOME(openedVars,result) /\ source_classLeafAt major majDom /\
   source_ihParts g targetClass(LENGTH tele)walked openDepth=SOME(openedVars,indices) /\
   major=source_getDefault(source_genClasses g)targetClass source_defaultMajor /\
   source_partialImages S cval evalEnv phi(source_fieldOpenImages f d openDepth)(hi+LENGTH ys)actualDepth indexReference callFrame /\
   source_agreeOff(source_closedHoles(hi+LENGTH ys)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH([]:source_nest_hole list))))indexReference candidate /\
   source_callsSound S cval evalEnv phi(source_pureKnot mode anyFuel) /\ source_boundVariables pfvs /\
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
     (source_storedClassMember(APPEND blocks[current])g classRead)(source_pureKnot mode anyFuel)genEnv p(MAP cv_type cvs)
     (source_storedClassMajor g classRead)owner m idx value(c_unionTagged(st_core S)c idx value) /\
    ((owner=0 /\ st_mem S value(st_app S(X m)idx)) \/
     (source_posDepth roots rows 0<source_posDepth roots rows owner /\
      ?frame. source_posAmbientNodeAdmissible S cval evalEnv phi rootPhi ctx base blocks current rows initial dt target owner
       (c_nestAddOwn(st_core S)G 0(source_lfpWidth current)(source_lfpIndexSpace S current rootPhi initial)X)frame /\
      st_mem S value(st_app S(source_lfpCarrier S(source_posDatum blocks current rows owner)
       (source_posAmbientLevels blocks current rows phi rootPhi owner)frame m)idx)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpFormerRecord S current evalEnv cval` ASSUME_TAC THENL
   [MP_TAC(SPEC `current:source_lfp_datum`(REWRITE_RULE[SOURCE_LFP_FORMER_RECORDS]
      (ASSUME `source_lfpFormerRecords S evalEnv cval(APPEND blocks[current])`))) THEN
    REWRITE_TAC[MEM_APPEND;MEM] THEN SIMP_TAC[];ALL_TAC] THEN
  ASSUME_TAC(REWRITE_RULE[LENGTH](ASSUME `source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH([]:source_nest_hole list)))leaf`)) THEN
  MP_TAC(REWRITE_RULE[SOURCE_POS_FIELD_LEAF;LENGTH]
   (ASSUME `source_posFieldLeaf ctx[]leaf roots`)) THEN
  REWRITE_TAC[ASSUME `source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx 0)leaf`] THEN DISCH_THEN(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `slot:num`(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `h:source_nest_hole` STRIP_ASSUME_TAC)))
   (X_CHOOSE_THEN `n:kname`(X_CHOOSE_THEN `us:klevel list`(X_CHOOSE_THEN `np:num`
    (X_CHOOSE_THEN `cs:(constant_val#num)list`(X_CHOOSE_THEN `ni:num`(X_CHOOSE_THEN `ty:kexpr`
     (X_CHOOSE_THEN `u:source_pos_tree` STRIP_ASSUME_TAC)))))))) THENL
   [SUBGOAL_THEN `slot<source_hiAt ctx 0` ASSUME_TAC THENL
     [MP_TAC(SPECL[`ctx:source_nest_ctx`;`[]:source_nest_hole list`;`slot:num`;`h:source_nest_hole`]SOURCE_NEST_HOLE_RANGE) THEN
      REWRITE_TAC[LENGTH] THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;SIMP_TAC[]];ALL_TAC] THEN
    SUBGOAL_THEN `MEM(source_keyName(source_holeKey h))(source_ctxNames ctx)` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`ctx:source_nest_ctx`;`[]:source_nest_hole list`;`slot:num`;`h:source_nest_hole`]SOURCE_NEST_ROOT_MEMBER) THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `Env_find priorEnv(source_keyName(source_holeKey h))=NONE` ASSUME_TAC THENL
     [MP_TAC(REWRITE_RULE[GSYM ALL_MEM](ASSUME `ALL(\name. Env_find priorEnv name=NONE)(source_ctxNames ctx)`)) THEN
      DISCH_THEN(MP_TAC o SPEC `source_keyName(source_holeKey h)`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;SIMP_TAC[]];ALL_TAC] THEN
      MP_TAC(source_anyfuel_installed_root_named_spec SOURCE_POS_AMBIENT_TYPED_ROOT_PREDECESSOR
     ["r",`source_pureKnot mode anyFuel`;"env",`evalEnv:kenv`;"find",`Env_find evalEnv`;
      "ctors",`checkedCtors:((constant_val#num)list)list`;"rd",`classRead:source_class_read`;
      "classes",`checkedMajors:source_target_major list`;"tys",`MAP cv_type(cvs:constant_val list)`;
      "tbl",`checkedTable:source_nest_ctor_nf list`;"generated",`source_genClasses g`;
      "rho",`baseRho:num->V`;"y",`value:V`;"stack",`[]:source_nest_hole list`;
      "leafDepth",`hi+LENGTH(ys:V list)`;"xs",`ys:V list`;
      "values",`MAP(\a. interp S cval evalEnv(source_readAt actualDepth a)phi callFrame)indices`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY(REFL_TAC) THEN
      TRY(REWRITE_TAC[GSYM(ASSUME `pfvs=source_ctxParams ctx`)] THEN FIRST_ASSUM ACCEPT_TAC) THEN
      TRY(REWRITE_TAC[GSYM(ASSUME `rho=source_lfpFrame S current rootPhi initial X`)] THEN FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[ASSUME `hi=source_hiAt ctx 0`] THEN FIRST[REFL_TAC;FIRST_ASSUM ACCEPT_TAC];
      STRIP_TAC] THEN
      EXISTS_TAC `0` THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ONE;ADD_CLAUSES;LT_0];
      REWRITE_TAC[SOURCE_POS_DATUM] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SOURCE_POS_DATUM;SOURCE_POS_AMBIENT_LEVELS;SOURCE_POS_TRUE_FRAME] THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      DISJ1_TAC THEN REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC];
    SUBGOAL_THEN `n=source_majorInd major` ASSUME_TAC THENL
     [MP_TAC(source_anyfuel_installed_root_named_spec SOURCE_POS_K53_KEY_NAMES
       ["r",`source_pureKnot mode anyFuel`;"env",`genEnv:kenv`;"tys",`MAP cv_type(cvs:constant_val list)`;
        "prog",`[]:source_nest_hole list`;"leafDepth",`hi+LENGTH(ys:V list)`;
        "dt",`openDepth:num`;"ys",`openedVars:kexpr list`]) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
       DISCH_THEN(CONJUNCTS_THEN2(MP_TAC o SPECL[`n:kname`;`us:klevel list`])(K ALL_TAC))] THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;SIMP_TAC[]];ALL_TAC] THEN
    ABBREV_TAC `N=source_storedDatum(APPEND blocks[current])n` THEN
    SUBGOAL_THEN `source_storedClassData(APPEND blocks[current])g classRead c=N` ASSUME_TAC THENL
     [REWRITE_TAC[SOURCE_STORED_CLASS_DATA;GSYM(ASSUME `major=source_storedClassMajor g classRead c`);
       GSYM(ASSUME `n=source_majorInd major`)] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `m=source_lfpMember N n` ASSUME_TAC THENL
     [REWRITE_TAC[ASSUME `m=source_storedClassMember(APPEND blocks[current])g classRead c`;
       SOURCE_STORED_CLASS_MEMBER;ASSUME `source_storedClassData(APPEND blocks[current])g classRead c=N`;
       GSYM(ASSUME `major=source_storedClassMajor g classRead c`);GSYM(ASSUME `n=source_majorInd major`)];ALL_TAC] THEN
    SUBGOAL_THEN `LENGTH(source_majorArgs major)=LENGTH(source_lfpParams N)` ASSUME_TAC THENL
     [MP_TAC(ASSUME `LENGTH(source_majorArgs major)=LENGTH(source_lfpParams(source_storedClassData(APPEND blocks[current])g classRead c))`) THEN
      REWRITE_TAC[ASSUME `source_storedClassData(APPEND blocks[current])g classRead c=N`];ALL_TAC] THEN
      SUBGOAL_THEN `source_nestInstType ctx hi(SourceNestKey n us(source_take np(getAppArgs leaf)))=INR(ni,ty)` ASSUME_TAC THENL
     [REWRITE_TAC[ASSUME `hi=source_hiAt ctx 0`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    MP_TAC(source_anyfuel_installed_root_named_spec SOURCE_ANYFUEL_POS_AMBIENT_SUPPORTED_ROOT_NAMED_PREDECESSOR
     ["stack",`[]:source_nest_hole list`;"leafRoots",`roots:source_pos_tree list`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;REFL_TAC;CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(X_CHOOSE_THEN `child:num`(X_CHOOSE_THEN `frame:num->V` STRIP_ASSUME_TAC))] THEN
    SUBGOAL_THEN `~(child=0)` ASSUME_TAC THENL [MP_TAC(ASSUME `0<child`) THEN REWRITE_TAC[LT_NZ];ALL_TAC] THEN
    EXISTS_TAC `child:num` THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      SIMP_TAC[SOURCE_POS_AMBIENT_LEVELS_NONROOT;ASSUME `~(child=0)`] THEN FIRST_ASSUM ACCEPT_TAC;
      SIMP_TAC[SOURCE_POS_AMBIENT_CHECKED_CLASS_TAG_NONROOT;ASSUME `~(child=0)`] THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
       EXISTS_TAC `frame:num->V` THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
        SIMP_TAC[SOURCE_POS_AMBIENT_LEVELS_NONROOT;ASSUME `~(child=0)`] THEN FIRST_ASSUM ACCEPT_TAC]]]]);;
let source_anyfuel_positivity_ambient_root_field_predecessor_theorems=[
 "SOURCE_ANYFUEL_POS_AMBIENT_ROOT_FIELD_PREDECESSOR",SOURCE_ANYFUEL_POS_AMBIENT_ROOT_FIELD_PREDECESSOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_positivity_ambient_root_field_predecessor_theorems;;
