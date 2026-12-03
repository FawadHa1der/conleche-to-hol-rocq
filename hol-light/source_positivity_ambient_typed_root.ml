(* Comparison executes in genEnv; all candidate typing and readings
   remain in evalEnv, including the historical context lookup. These
   environments are independent and are never identified. *)
(* The actual root selected call derives its callee index fit from
   the graded normalized leaf, then concludes the concrete own predecessor. *)
open Con_leche;;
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
open Source_positivity_ambient_root_indices;;
open Source_positivity_ambient_root_descent;;
open Source_positivity_ambient_graph_relation;;
open Source_checked_class_tag_point;;
open Source_checked_class_fit_from_owner;;
let SOURCE_POS_AMBIENT_TYPED_ROOT_PREDECESSOR = prove
 (`!r env genEnv evalEnv p cvs find ctx holes ctors rd classes tys tbl generated major S cval phi rootPhi rho prefix
   blocks current g c initial initialBase idx y priorEnv priorVal slot h stack d nf leafDepth leaf roots f field tele majDom walked openDepth openedVars result ty m targetClass indices actualDepth indexReference callFrame candidate values rows dt target xs X.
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
   source_nestHoleAt ctx[]slot=SOME h /\ Env_find priorEnv(source_keyName(source_holeKey h))=NONE /\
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
   stack=[] /\ source_ctxFind ctx=Env_find evalEnv /\
   source_framedTypeAt S cval evalEnv phi candidate leafDepth leaf /\
   leafDepth=source_hiAt ctx 0+LENGTH xs /\
   candidate=source_consValues xs(source_lfpFrame S current rootPhi initial X) /\
   st_mem S y(interp S cval evalEnv(source_readAt leafDepth leaf)phi candidate) ==>
   m<source_lfpWidth current /\ st_mem S idx(source_lfpIndexSpace S current rootPhi initial m) /\
   source_posAmbientCheckedClassTag S cval evalEnv phi rootPhi ctx blocks current rows initial dt target
    (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)
    (source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S cval evalEnv phi rho prefix g rd)
    (source_storedClassMember(APPEND blocks[current])g rd)r genEnv p tys(source_storedClassMajor g rd)
    0 m idx y(c_unionTagged(st_core S)c idx y) /\ st_mem S y(st_app S(X m)idx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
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
  MP_TAC(source_root_hole_target_at_spec SOURCE_POS_AMBIENT_GRADED_ROOT_INDICES
   ["env",`evalEnv:kenv`;"phi",`phi:kname->num`;"levels",`rootPhi:kname->num`;"D",`current:source_lfp_datum`;
    "params",`initial:num->V`;"d",`leafDepth:num`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    FIRST_ASSUM(fun th->ACCEPT_TAC(REWRITE_RULE[ASSUME `(stack:source_nest_hole list)=[]`;LENGTH]th));DISCH_TAC] THEN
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
  MP_TAC(source_root_hole_target_at_spec SOURCE_POS_AMBIENT_ROOT_HOLE_DESCENT
   ["env",`evalEnv:kenv`;"levels",`rootPhi:kname->num`;"D",`current:source_lfp_datum`;"params",`initial:num->V`;
    "d",`leafDepth:num`;"indices",`values:V list`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[GSYM(ASSUME `idx=source_tupW S(source_lfpIndexLevel current rootPhi m)values`)] THEN STRIP_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[SOURCE_POS_AMBIENT_CHECKED_CLASS_TAG_ROOT;
   ASSUME `m=source_storedClassMember(APPEND blocks[current])g rd c`] THEN FIRST_ASSUM ACCEPT_TAC);;
let source_positivity_ambient_typed_root_theorems=["SOURCE_POS_AMBIENT_TYPED_ROOT_PREDECESSOR",SOURCE_POS_AMBIENT_TYPED_ROOT_PREDECESSOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY AMBIENT TYPED ROOT VERIFIED] %s\n%!" name)source_positivity_ambient_typed_root_theorems;;
