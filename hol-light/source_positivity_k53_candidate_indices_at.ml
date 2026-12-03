(* The exact K.53/IH index vector agrees with the candidate leaf in an
   independent interpretation environment. The actual comparison remains
   in the constructor-generation environment throughout. *)
open Con_leche;;
open Source_positivity_k53_ih_indices_at;;
open Source_positivity_leaf_index_guards;;
open Source_positivity_scoped_leaf;;
open Source_leaf_index_reading;;
open Source_syntax;;
let SOURCE_POS_K53_NAMED_IH_INDICES_AT = prove
 (`!r env p tys major ctx prog d nf leafDepth leaf roots f dt field tele majDom walked ys result g t indices
   S cval evalEnv phi depth target rho candidate leafName leafLevels cs.
   source_posScopedPath ctx prog d nf leafDepth leaf /\ source_posFieldLeaf ctx prog leaf roots /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))leaf /\
   source_hiAt ctx(LENGTH prog)<=d /\
   (!i h. f i=SOME h ==> source_bvarBound h=0) /\
   (!i. i<source_hiAt ctx(LENGTH prog) ==> f i=source_nestHoleImg ctx prog i) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars f nf) /\
   source_targetK53 r env p tys major tele majDom field=INR T /\
   source_stripPis(LENGTH tele)walked=SOME(tele,majDom) /\
   source_openPisAtFvars(LENGTH tele)walked dt=SOME(ys,result) /\
   source_ihParts g t(LENGTH tele)walked dt=SOME(ys,indices) /\
   major=source_getDefault(source_genClasses g)t source_defaultMajor /\
   source_partialImages S cval evalEnv phi(source_fieldOpenImages f d dt)leafDepth depth rho target /\
   source_agreeOff(source_closedHoles leafDepth(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog)))rho candidate /\
   getAppFn leaf=EConst leafName leafLevels /\
   source_nestContainer ctx leafName=SOME(LENGTH(source_majorArgs major),cs) ==>
   MAP(\a. interp S cval evalEnv(source_readAt depth a)phi target)indices=
    MAP(\a. interp S cval evalEnv(source_readAt leafDepth a)phi candidate)
     (source_drop(LENGTH(source_majorArgs major))(getAppArgs leaf))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_POS_K53_IH_RESTORED_INDICES_AT)))SOURCE_POS_K53_IH_RESTORED_INDICES_AT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `source_fvarRange leaf<=leafDepth /\ source_bvarBound leaf=0` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`d:num`;`nf:kexpr`;`leafDepth:num`;`leaf:kexpr`]
     SOURCE_POS_SCOPED_PATH_FRAME) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[SOURCE_FRAME] THEN MESON_TAC[SOURCE_WSCOPED_RANGE]];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`leaf:kexpr`;`roots:source_pos_tree list`;
   `leafName:kname`;`leafLevels:klevel list`;`LENGTH(source_majorArgs major)`;`cs:(constant_val#num)list`]
   SOURCE_POS_NAMED_LEAF_INDEX_GUARDS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  TRANS_TAC EQ_TRANS `MAP(\a. interp S cval evalEnv(source_readAt depth a)phi target)
    (source_drop(LENGTH(source_majorArgs major))(getAppArgs(source_replaceFVars(source_fieldOpenImages f d dt)leaf)))` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_RESTORED_NAMED_INDEX_READING THEN
  MAP_EVERY EXISTS_TAC[`rho:num->V`;`source_ctxNames ctx`;`source_ctxNumParams ctx`;
   `source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;`leafName:kname`;`leafLevels:klevel list`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let SOURCE_POS_K53_HOLE_IH_INDICES_AT = prove
 (`!r env p tys major ctx prog d nf leafDepth leaf roots f dt field tele majDom walked ys result g t indices
   S cval evalEnv phi depth target rho candidate slot ty holeName holeLevels saved.
   source_posScopedPath ctx prog d nf leafDepth leaf /\ source_posFieldLeaf ctx prog leaf roots /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))leaf /\
   source_hiAt ctx(LENGTH prog)<=d /\
   (!i h. f i=SOME h ==> source_bvarBound h=0) /\
   (!i. i<source_hiAt ctx(LENGTH prog) ==> f i=source_nestHoleImg ctx prog i) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars f nf) /\
   source_targetK53 r env p tys major tele majDom field=INR T /\
   source_stripPis(LENGTH tele)walked=SOME(tele,majDom) /\
   source_openPisAtFvars(LENGTH tele)walked dt=SOME(ys,result) /\
   source_ihParts g t(LENGTH tele)walked dt=SOME(ys,indices) /\
   major=source_getDefault(source_genClasses g)t source_defaultMajor /\
   source_partialImages S cval evalEnv phi(source_fieldOpenImages f d dt)leafDepth depth rho target /\
   source_agreeOff(source_closedHoles leafDepth(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog)))rho candidate /\
   getAppFn leaf=EFVar slot ty /\
   source_fieldOpenImages f d dt slot=SOME(mkAppN(EConst holeName holeLevels)saved) /\
   LENGTH saved=LENGTH(source_majorArgs major) ==>
   MAP(\a. interp S cval evalEnv(source_readAt depth a)phi target)indices=
    MAP(\a. interp S cval evalEnv(source_readAt leafDepth a)phi candidate)(getAppArgs leaf)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_POS_K53_IH_RESTORED_INDICES_AT)))SOURCE_POS_K53_IH_RESTORED_INDICES_AT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `source_fvarRange leaf<=leafDepth /\ source_bvarBound leaf=0` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`d:num`;`nf:kexpr`;`leafDepth:num`;`leaf:kexpr`]
     SOURCE_POS_SCOPED_PATH_FRAME) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[SOURCE_FRAME] THEN MESON_TAC[SOURCE_WSCOPED_RANGE]];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`leaf:kexpr`;`roots:source_pos_tree list`;
   `slot:num`;`ty:kexpr`]SOURCE_POS_HOLE_LEAF_INDEX_GUARDS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  TRANS_TAC EQ_TRANS `MAP(\a. interp S cval evalEnv(source_readAt depth a)phi target)
    (source_drop(LENGTH(source_majorArgs major))(getAppArgs(source_replaceFVars(source_fieldOpenImages f d dt)leaf)))` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`evalEnv:kenv`;`phi:kname->num`;
   `source_fieldOpenImages f d dt`;`leafDepth:num`;`depth:num`;`rho:num->V`;`target:num->V`;`candidate:num->V`;
   `source_ctxNames ctx`;`source_ctxNumParams ctx`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;
   `leaf:kexpr`;`slot:num`;`ty:kexpr`;`holeName:kname`;`holeLevels:klevel list`;`saved:kexpr list`]
   SOURCE_RESTORED_HOLE_INDEX_READING) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[ASSUME `LENGTH(saved:kexpr list)=LENGTH(source_majorArgs major)`] THEN DISCH_THEN ACCEPT_TAC]);;
let source_positivity_k53_candidate_indices_at_theorems=[
 "SOURCE_POS_K53_NAMED_IH_INDICES_AT",SOURCE_POS_K53_NAMED_IH_INDICES_AT;
 "SOURCE_POS_K53_HOLE_IH_INDICES_AT",SOURCE_POS_K53_HOLE_IH_INDICES_AT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY K53 CANDIDATE INDICES AT VERIFIED] %s\n%!" name)source_positivity_k53_candidate_indices_at_theorems;;
