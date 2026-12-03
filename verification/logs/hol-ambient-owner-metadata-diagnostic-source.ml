(* The executed hole and its computed finite owner determine the actual
   stored member. The accepted forest supplies its context and readback;
   K.53 in the independent generation environment identifies the callee. *)
open Con_leche;;
open Source_positivity_group_owner_member;;
open Source_positivity_group_owner_image;;
open Source_positivity_expansion_indexed_context;;
open Source_positivity_expansion_selected_datum;;
open Source_positivity_member_class_data;;
open Source_positivity_k53_key_names;;
open Source_positivity_extended_readback;;
open Source_positivity_certified_support;;
open Source_positivity_bound_certificate;;
open Source_positivity_instantiated_certificate;;
open Source_positivity_certified_forest;;
open Source_positivity_leaf_keys;;
open Source_positivity_owner_domain;;
open Source_positivity_selected_datum;;
open Source_stored_lfp_state;;
open Source_stored_lfp_signature;;
open Source_stored_lfp_names;;
open Source_stored_group_selection;;
open Source_generated_stored_maps;;
open Source_parameter_key_context;;
open Source_hole_spines;;
let source_ambient_owner_metadata_spec th bindings =
 ISPECL(List.map(fun v->try List.assoc(fst(dest_var v))bindings with Not_found->v)
  (fst(strip_forall(concl th))))th;;
let source_owner_metadata_accept goal =
 try (FIRST_ASSUM ACCEPT_TAC)goal with Failure msg ->
  Printf.printf "[OWNER METADATA UNMATCHED] %s\n%!" msg;
  print_term(snd goal);print_newline();raise(Failure msg);;
let SOURCE_POS_AMBIENT_OWNER_METADATA = prove
 (`!S evalEnv genEnv cval phi mode blocks current ctx tbl base roots rows dt target b t callerProg callerUs callerDs grp
   slot h owner node D n ownerProg ls ds hi reference p cvs g classRead c m major stack d nf leafDepth leaf ty
   f openDepth field tele majDom walked openedVars result prefix baseRho generatedValues actualDepth.
   SetTheory S /\ GradedEnvModel S evalEnv cval /\ source_envScoped evalEnv /\
   (!k. source_callsSound S cval evalEnv phi(source_pureKnot mode k)) /\
   source_lfpFormerRecords S evalEnv cval(APPEND blocks[current]) /\
   source_lfpStoredRecords S evalEnv cval blocks /\ source_posExpansionScope evalEnv blocks(source_ctxNames ctx) /\
   source_lfpCtorSyntaxCoverage evalEnv blocks /\ source_lfpCtorReturnGuardCoverage evalEnv blocks /\
   source_lfpCtorResultCoverage evalEnv blocks /\ source_lfpConstructorCoverage S evalEnv blocks /\
   source_lfpShapeCoverage blocks /\ source_lfpNameCoverage evalEnv cval blocks /\
   source_ctxFind ctx=Env_find evalEnv /\ source_lfpNames current=source_ctxNames ctx /\ LENGTH base=source_hiAt ctx 0 /\
   source_posBoundCertifiedForest(source_core mode)evalEnv ctx tbl base roots /\
   source_posForestSupport evalEnv ctx roots /\ ALL(source_posLeafKey ctx)(source_posForest roots) /\
   ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=source_ctxNumParams ctx)(source_ctxParams ctx) /\
   GSat S cval evalEnv(source_variableContext base)phi(source_posReadback S cval evalEnv phi ctx[]dt target) /\
   rows=source_posAnnotateForest roots 1 0 /\ 1<=b /\ b<1+LENGTH(source_posForest roots) /\
   t=source_posIndexedNode rows b /\ callerProg=source_posAnc t /\
   callerUs=source_keyLevels(source_posKey t) /\ callerDs=source_keyArgs(source_posKey t) /\ grp=source_posGroup t /\
   stack=source_posGroupStack ctx callerProg callerUs callerDs grp /\
   source_nestHoleAt ctx stack slot=SOME h /\
   owner=(if slot<source_hiAt ctx(LENGTH callerProg) then source_posOwnerAt ctx rows b slot else b) /\ ~(owner=0) /\
   node=source_posIndexedNode rows owner /\ D=source_posDatum blocks current rows owner /\
   n=source_keyName(source_holeKey h) /\ ownerProg=source_posAnc node /\
   ls=source_keyLevels(source_posKey node) /\ ds=source_keyArgs(source_posKey node) /\
   hi=source_hiAt ctx(LENGTH ownerProg) /\ reference=source_posReadback S cval evalEnv phi ctx ownerProg dt target /\
   source_posScopedPath ctx stack d nf leafDepth leaf /\ source_posFieldLeaf ctx stack leaf(source_posKids t) /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH stack))leaf /\
   source_hiAt ctx(LENGTH stack)<=d /\
   (!i e. f i=SOME e ==> source_bvarBound e=0) /\
   (!i. i<source_hiAt ctx(LENGTH stack) ==> f i=source_nestHoleImg ctx stack i) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars f nf) /\
   source_targetK53(source_core mode)genEnv p(MAP cv_type cvs)major tele majDom field=INR T /\
   source_stripPis(LENGTH tele)walked=SOME(tele,majDom) /\
   source_openPisAtFvars(LENGTH tele)walked openDepth=SOME(openedVars,result) /\ source_classLeafAt major majDom /\
   getAppFn leaf=EFVar slot ty /\ major=source_storedClassMajor g classRead c /\
   m=source_storedClassMember(APPEND blocks[current])g classRead c /\
   LENGTH(source_majorArgs major)=LENGTH(source_lfpParams(source_storedClassData(APPEND blocks[current])g classRead c)) /\
   source_ctxNumParams ctx<=dt /\ dt=LENGTH(source_genPrefix g) /\ target=source_consValues prefix baseRho /\
   actualDepth=dt+LENGTH generatedValues ==>
   owner<1+LENGTH(source_posForest roots) /\ MEM D blocks /\ source_lfpFormerRecord S D evalEnv cval /\
   MEM(source_keyName(source_posKey node))(source_lfpNames D) /\ MEM n(source_lfpNames D) /\
   source_storedClassData(APPEND blocks[current])g classRead c=D /\ m=source_lfpMember D n /\
   m<source_lfpWidth D /\ source_nthOption(source_lfpNames D)m=SOME n /\
   LENGTH(source_majorArgs major)=LENGTH(source_lfpParams D) /\ LENGTH ds=LENGTH(source_majorArgs major) /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval evalEnv /\ source_posInstNode ctx node /\
   source_lfpKeyContextAt S D evalEnv cval phi ls ds hi(source_posStackVariables ctx ownerProg base)reference /\
   source_partialImages S cval evalEnv phi(source_nestHoleImg ctx ownerProg)hi actualDepth reference
    (source_consValues generatedValues target) /\
   (?cv caps. source_lfpFormerEntry D evalEnv m n cv caps)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\t. source_posOcc t=[])roots /\
   ALL(source_posNodeFrame(source_core mode)evalEnv ctx)(source_posForest roots) /\
   ALL(source_posInstNode ctx)(source_posForest roots)` STRIP_ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[SOURCE_POS_BOUND_CERTIFIED_FOREST;SOURCE_POS_INST_CERTIFIED_FOREST;SOURCE_POS_CERTIFIED_FOREST]
     (ASSUME `source_posBoundCertifiedForest(source_core mode)evalEnv ctx tbl base roots`)) THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_posPositiveContainerKey ctx)(source_posForest roots)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_posForestSupport evalEnv ctx roots`) THEN REWRITE_TAC[SOURCE_POS_FOREST_SUPPORT] THEN SIMP_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. source_bvarBound a=0)(source_ctxParams ctx)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=source_ctxNumParams ctx)(source_ctxParams ctx)`) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(source_ambient_owner_metadata_spec SOURCE_POS_GROUP_HOLE_OWNER_MEMBER
   ["r",`source_core mode`;"env",`evalEnv:kenv`;"prog",`callerProg:source_nest_hole list`;
    "us",`callerUs:klevel list`;"ds",`callerDs:kexpr list`]) THEN
  REWRITE_TAC[GSYM(ASSUME `stack=source_posGroupStack ctx callerProg callerUs callerDs(grp:(kname#kexpr)list)`)] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_owner_metadata_accept;
   REWRITE_TAC[GSYM(ASSUME `n=source_keyName(source_holeKey h)`);GSYM(ASSUME `node=source_posIndexedNode rows owner`)] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `1<=owner` ASSUME_TAC THENL
   [MP_TAC(ASSUME `~(owner=0)`) THEN REWRITE_TAC[LE_1];ALL_TAC] THEN
  SUBGOAL_THEN `MEM node(source_posForest roots)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `node=source_posIndexedNode rows owner`;ASSUME `rows=source_posAnnotateForest roots 1 0`] THEN
    MATCH_MP_TAC SOURCE_POS_INDEXED_NODE_MEMBER THEN CONJ_TAC THEN source_owner_metadata_accept;ALL_TAC] THEN
  MAP_EVERY (fun tm -> MP_TAC(MATCH_MP(SPEC `node:source_pos_tree`(REWRITE_RULE[GSYM ALL_MEM](ASSUME tm)))
    (ASSUME `MEM node(source_posForest roots)`)) THEN STRIP_TAC)
   [`ALL(source_posLeafKey ctx)(source_posForest roots)`;
    `ALL(source_posPositiveContainerKey ctx)(source_posForest roots)`;
    `ALL(source_posInstNode ctx)(source_posForest roots)`;
    `ALL(source_posNodeFrame(source_core mode)evalEnv ctx)(source_posForest roots)`] THEN
  MP_TAC(source_ambient_owner_metadata_spec SOURCE_POS_EXPANSION_INDEXED_CONTEXT
   ["env",`evalEnv:kenv`;"b",`owner:num`;"t",`node:source_pos_tree`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_owner_metadata_accept;
   REWRITE_TAC[GSYM(ASSUME `ownerProg=source_posAnc node`);GSYM(ASSUME `ls=source_keyLevels(source_posKey node)`);
    GSYM(ASSUME `ds=source_keyArgs(source_posKey node)`);GSYM(ASSUME `hi=source_hiAt ctx(LENGTH(ownerProg:source_nest_hole list))`);
    GSYM(ASSUME `reference=source_posReadback S cval evalEnv phi ctx ownerProg dt target`)] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `MEM n(source_lfpNames D)` ASSUME_TAC THENL
   [MP_TAC(SPEC `n:kname`(ASSUME `!name. MEM name(MAP FST(source_posGroup node)) <=> MEM name(source_lfpNames D)`)) THEN
    REWRITE_TAC[ASSUME `MEM n(MAP FST(source_posGroup node))`];ALL_TAC] THEN
  SUBGOAL_THEN `D=source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey node))` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `D=source_posDatum blocks current rows owner`;SOURCE_POS_DATUM;ASSUME `~(owner=0)`;
     GSYM(ASSUME `node=source_posIndexedNode rows owner`)];ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF]
   (source_ambient_owner_metadata_spec SOURCE_POS_EXPANSION_NODE_SELECTED_DATUM
    ["env",`evalEnv:kenv`;"r",`source_core mode`;"t",`node:source_pos_tree`])) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(source_owner_metadata_accept) THEN
   MP_TAC(ASSUME `source_posLeafKey ctx node`) THEN REWRITE_TAC[SOURCE_POS_LEAF_KEY] THEN SIMP_TAC[];
   REWRITE_TAC[GSYM(ASSUME `D=source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey node))`)] THEN STRIP_TAC] THEN
  MP_TAC(source_ambient_owner_metadata_spec SOURCE_POS_GROUP_HOLE_OWNER_IMAGE
   ["ts",`roots:source_pos_tree list`;"r",`source_core mode`;"env",`evalEnv:kenv`;"prog",`callerProg:source_nest_hole list`;
    "us",`callerUs:klevel list`;"ds",`callerDs:kexpr list`;"dt",`openDepth:num`]) THEN
  REWRITE_TAC[GSYM(ASSUME `stack=source_posGroupStack ctx callerProg callerUs callerDs(grp:(kname#kexpr)list)`)] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_owner_metadata_accept;
   REWRITE_TAC[GSYM(ASSUME `node=source_posIndexedNode rows owner`);GSYM(ASSUME `ownerProg=source_posAnc node`);
    GSYM(ASSUME `ls=source_keyLevels(source_posKey node)`);GSYM(ASSUME `ds=source_keyArgs(source_posKey node)`);
    GSYM(ASSUME `n=source_keyName(source_holeKey h)`)] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `n=source_majorInd major` ASSUME_TAC THENL
   [MP_TAC(source_ambient_owner_metadata_spec SOURCE_POS_K53_KEY_NAMES
     ["r",`source_core mode`;"env",`genEnv:kenv`;"tys",`MAP cv_type(cvs:constant_val list)`;
      "prog",`stack:source_nest_hole list`;"roots",`source_posKids t`;"dt",`openDepth:num`;"ys",`openedVars:kexpr list`]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_owner_metadata_accept;
     DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    DISCH_THEN(MP_TAC o SPECL[`slot:num`;`ty:kexpr`;`n:kname`;`ls:klevel list`;
     `MAP(source_replaceFVars(source_nestHoleImg ctx ownerProg))(ds:kexpr list)`]) THEN
    ANTS_TAC THENL [CONJ_TAC THEN source_owner_metadata_accept;SIMP_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `MEM D(APPEND blocks[current])` ASSUME_TAC THENL
   [REWRITE_TAC[MEM_APPEND] THEN DISJ1_TAC THEN source_owner_metadata_accept;ALL_TAC] THEN
  MP_TAC(source_ambient_owner_metadata_spec SOURCE_POS_NODE_MEMBER_CLASS_DATA
   ["env",`evalEnv:kenv`;"b",`owner:num`;"rd",`classRead:source_class_read`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(source_owner_metadata_accept) THEN
   REWRITE_TAC[GSYM(ASSUME `node=source_posIndexedNode rows owner`);
    GSYM(ASSUME `major=source_storedClassMajor g classRead c`);GSYM(ASSUME `n=source_majorInd major`)] THEN
   FIRST[REFL_TAC;source_owner_metadata_accept];STRIP_TAC] THEN
  SUBGOAL_THEN `m=source_lfpMember D n` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `m=source_storedClassMember(APPEND blocks[current])g classRead c`;
     ASSUME `source_storedClassMember(APPEND blocks[current])g classRead c=source_lfpMember D n`];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_lfpNames D)m=SOME n /\ m<source_lfpMembers D` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`D:source_lfp_datum`;`n:kname`]SOURCE_LFP_MEMBER_SELECTED) THEN
    ANTS_TAC THENL [source_owner_metadata_accept;REWRITE_TAC[GSYM(ASSUME `m=source_lfpMember D n`)] THEN SIMP_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpFormerSyntax D evalEnv /\ source_lfpWidth D=source_lfpMembers D` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_lfpFormerRecord S D evalEnv cval`) THEN REWRITE_TAC[SOURCE_LFP_FORMER_RECORD] THEN SIMP_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?cv caps. source_lfpFormerEntry D evalEnv m n cv caps` ASSUME_TAC THENL
   [MP_TAC(SPECL[`m:num`;`n:kname`](REWRITE_RULE[SOURCE_LFP_FORMER_SYNTAX]
     (ASSUME `source_lfpFormerSyntax D evalEnv`))) THEN
    ANTS_TAC THENL [source_owner_metadata_accept;SIMP_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_majorArgs major)=LENGTH(source_lfpParams D)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `LENGTH(source_majorArgs major)=LENGTH(source_lfpParams(source_storedClassData(APPEND blocks[current])g classRead c))`) THEN
    REWRITE_TAC[ASSUME `source_storedClassData(APPEND blocks[current])g classRead c=D`];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH ds=LENGTH(source_lfpParams D)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_lfpKeyContextAt S D evalEnv cval phi ls ds hi(source_posStackVariables ctx ownerProg base)reference`) THEN
    REWRITE_TAC[SOURCE_LFP_KEY_CONTEXT_AT] THEN
    DISCH_THEN(fun th->MP_TAC(MATCH_MP SOURCE_SPINE_FIT_LENGTH(List.nth(CONJUNCTS th)3))) THEN
    REWRITE_TAC[LENGTH_MAP] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval evalEnv` ASSUME_TAC THENL
   [MP_TAC(SPEC `D:source_lfp_datum`(REWRITE_RULE[SOURCE_LFP_NAME_COVERAGE]
     (ASSUME `source_lfpNameCoverage evalEnv cval blocks`))) THEN ANTS_TAC THENL [source_owner_metadata_accept;SIMP_TAC[]];ALL_TAC] THEN
  MP_TAC(source_ambient_owner_metadata_spec SOURCE_POS_EXTENDED_READBACK_IMAGES
   ["env",`evalEnv:kenv`;"r",`source_core mode`;"normalEnv",`evalEnv:kenv`;"xs",`generatedValues:V list`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_owner_metadata_accept;
   REWRITE_TAC[GSYM(ASSUME `ownerProg=source_posAnc node`);GSYM(ASSUME `hi=source_hiAt ctx(LENGTH(ownerProg:source_nest_hole list))`);
    GSYM(ASSUME `reference=source_posReadback S cval evalEnv phi ctx ownerProg dt target`);
    GSYM(ASSUME `actualDepth=dt+LENGTH(generatedValues:V list)`)] THEN DISCH_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(source_owner_metadata_accept) THEN
  REWRITE_TAC[ASSUME `source_lfpWidth D=source_lfpMembers D`;ASSUME `LENGTH ds=LENGTH(source_lfpParams D)`;
   ASSUME `LENGTH(source_majorArgs major)=LENGTH(source_lfpParams D)`] THEN FIRST[REFL_TAC;source_owner_metadata_accept]);;
let source_positivity_ambient_owner_metadata_theorems=[
 "SOURCE_POS_AMBIENT_OWNER_METADATA",SOURCE_POS_AMBIENT_OWNER_METADATA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY AMBIENT OWNER METADATA VERIFIED] %s\n%!" name)source_positivity_ambient_owner_metadata_theorems;;
