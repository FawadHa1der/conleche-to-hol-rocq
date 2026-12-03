(* Executed constructor-generation comparison uses the installed model;
   its typed saved key and restored images are derived in the historical
   model and transported by the actual installation extension. *)
open Con_leche;;
open Source_positivity_k53_hole_checked_tag;;
open Source_parameter_key_transfer;;
open Source_retained_partial_images;;
open Source_former_context_transfer;;
open Source_positivity_retained_frames;;
open Source_nest_images_resolution;;
open Source_positivity_admissible_values;;
open Source_positivity_readback_context;;
let SOURCE_POS_K53_INSTALLED_HOLE_TAG = prove
 (`!S cval env next out phi r target p pfvs cvs extra ctx blocks current rows initial dt target0 b node D m n cv caps
   prog ls ds hi reference vars g rd rho prefix fields c idx y major stack d nf leafDepth leaf roots f openDepth field tele majDom walked ys result slot ty.
   GradedTransfer S cval env next out /\ source_retainedNames cval env next out /\
   ALL(source_resolved env)(source_ctxNames ctx) /\ ALL(source_constsResolve env)(source_ctxParams ctx) /\
   ALL(\h. source_resolved env(source_keyName(source_holeKey h)) /\
    ALL(source_constsResolve env)(source_keyArgs(source_holeKey h)))prog /\
   SetTheory S /\ GradedEnvModel S out next /\ source_callsSound S next out phi r /\ source_boundVariables pfvs /\
   GSat S cval env(source_variableContext pfvs)phi(source_dropFrame extra target) /\ source_memberNames p=MAP cv_name cvs /\
   ALL(\cv. cv_lparams cv=source_blockLps p /\ source_closedWithParams(source_blockLps p)(cv_type cv) /\
     ?caps. Env_find out(cv_name cv)=SOME(CIIndAll cv caps))cvs /\
   ~(b=0) /\ node=source_posIndexedNode rows b /\ D=source_posDatum blocks current rows b /\
   prog=source_posAnc node /\ ls=source_keyLevels(source_posKey node) /\ ds=source_keyArgs(source_posKey node) /\
   source_lfpFormerRecords S out next(APPEND blocks[current]) /\ MEM D(APPEND blocks[current]) /\
   MEM(source_keyName(source_posKey node))(source_lfpNames D) /\ MEM n(source_lfpNames D) /\
   m=source_lfpMember D n /\ hi=source_hiAt ctx(LENGTH prog) /\
   reference=source_posReadback S cval env phi ctx prog dt target0 /\
   source_lfpFormerRecord S D out next /\ source_lfpFormerEntry D out m n cv caps /\
   source_nthOption(source_lfpNames D)m=SOME n /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)next out /\
   source_lfpKeyContextAt S D env cval phi ls ds hi vars reference /\
   source_partialImages S cval env phi(source_nestHoleImg ctx prog)hi(LENGTH(pfvs:kexpr list)+extra)reference target /\
   source_generationReady g /\ major=source_storedClassMajor g rd c /\
   source_majorOpeners major=pfvs /\
   LENGTH(source_majorArgs major)=LENGTH(source_lfpParams D) /\
   target=source_consValues fields(source_consValues prefix rho) /\
   LENGTH(pfvs:kexpr list)+extra=LENGTH(source_genPrefix g)+LENGTH(fields:V list) /\
   st_mem S(c_unionTagged(st_core S)c idx y)(source_fittedClassUnion S(LENGTH(source_readClasses rd))
    (source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)
    (source_storedClassParams S next out phi rho prefix g rd)(source_storedClassMember(APPEND blocks[current])g rd)) /\
   source_posScopedPath ctx stack d nf leafDepth leaf /\ source_posFieldLeaf ctx stack leaf roots /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH stack))leaf /\
   source_hiAt ctx(LENGTH stack)<=d /\
   (!i h. f i=SOME h ==> source_bvarBound h=0) /\
   (!i. i<source_hiAt ctx(LENGTH stack) ==> f i=source_nestHoleImg ctx stack i) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars f nf) /\
   source_targetK53 r out p(MAP cv_type cvs)major tele majDom field=INR T /\
   source_stripPis(LENGTH tele)walked=SOME(tele,majDom) /\
   source_openPisAtFvars(LENGTH tele)walked openDepth=SOME(ys,result) /\ source_classLeafAt major majDom /\
   getAppFn leaf=EFVar slot ty /\
   source_fieldOpenImages f d openDepth slot=
    SOME(mkAppN(EConst n ls)(MAP(source_replaceFVars(source_nestHoleImg ctx prog))ds)) /\
   LENGTH ds=LENGTH(source_majorArgs major) ==>
   source_posCheckedClassTag S next out phi ctx blocks current rows initial dt target0
    (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)
    (source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S next out phi rho prefix g rd)
    (source_storedClassMember(APPEND blocks[current])g rd)r out p(MAP cv_type cvs)(source_storedClassMajor g rd)
    b m idx y(c_unionTagged(st_core S)c idx y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GSat S next out(source_variableContext pfvs)phi(source_dropFrame extra target)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GSAT_GRADED_TRANSFER THEN MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpKeyContextAt S D out next phi ls ds hi vars reference` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cval:kname->(kname->num)->V`;`env:kenv`;
     `next:kname->(kname->num)->V`;`out:kenv`;`phi:kname->num`;`ls:klevel list`;`ds:kexpr list`;
     `hi:num`;`vars:kexpr list`;`reference:num->V`]SOURCE_LFP_KEY_CONTEXT_TRANSFER) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `source_partialImages S next out phi(source_nestHoleImg ctx prog)hi
   (LENGTH(pfvs:kexpr list)+extra)reference target` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`next:kname->(kname->num)->V`;
     `out:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
     `LENGTH(pfvs:kexpr list)+extra`;`reference:num->V`;`target:num->V`]SOURCE_RETAINED_NEST_PARTIAL_IMAGES) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[GSYM(ASSUME `hi=source_hiAt ctx(LENGTH(prog:source_nest_hole list))`)] THEN
     DISCH_THEN(fun th->REWRITE_TAC[th]) THEN FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `reference=source_posReadback S next out phi ctx prog dt target0` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `reference=source_posReadback S cval env phi ctx prog dt target0`;SOURCE_POS_READBACK] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC SOURCE_RETAINED_READBACK_FRAME THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    MP_TAC(SPECL[`prog:source_nest_hole list`;`ctx:source_nest_ctx`;`env:kenv`]SOURCE_NEST_HOLE_IMAGES_RESOLVED) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;MESON_TAC[]];ALL_TAC] THEN
  MP_TAC(ISPECL(List.map(fun v->match fst(dest_var v)with
   | "env"->`out:kenv` | "cval"->`next:kname->(kname->num)->V` | _->v)
   (fst(strip_forall(concl SOURCE_POS_K53_HOLE_CHECKED_TAG))))SOURCE_POS_K53_HOLE_CHECKED_TAG) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let source_positivity_installed_hole_tag_theorems=["SOURCE_POS_K53_INSTALLED_HOLE_TAG",SOURCE_POS_K53_INSTALLED_HOLE_TAG];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY INSTALLED HOLE TAG VERIFIED] %s\n%!" name)source_positivity_installed_hole_tag_theorems;;
