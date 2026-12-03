(* Actual K.53 root-hole execution selects an own class and the fresh
   current datum. The canonical root comparison and true root parameter
   frame are then proved from the actual class-building loops. *)
open Con_leche;;
open Source_block_ambient_root_checked_tag;;
open Source_root_field_open_image;;
open Source_positivity_k53_key_names;;
open Source_generated_current_name_own;;
open Source_stored_current_datum;;
open Source_generated_stored_maps;;
let SOURCE_BLOCK_AMBIENT_HOLE_ROOT_CHECKED_TAG = prove
 (`!r env genEnv p cvs find ctx holes ctors rd classes tys tbl generated major S cval phi rootPhi rho prefix
   blocks current g c initial initialBase idx y priorEnv priorVal slot h stack d nf leafDepth leaf roots f field tele majDom walked openDepth openedVars result ty evalEnv.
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
   source_classLeafAt major majDom /\ getAppFn leaf=EFVar slot ty ==>
   source_majorInd major=source_keyName(source_holeKey h) /\
   source_storedClassData(APPEND blocks[current])g rd c=current /\ ~(source_majorMember major=NONE) /\
   source_checkedClassTag S(LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)
    (source_storedClassLevels(APPEND blocks[current])g rd phi)
    (source_storedClassParams S cval evalEnv phi rho prefix g rd)(source_storedClassMember(APPEND blocks[current])g rd)
    r genEnv p tys ctx[](MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_storedClassMajor g rd)
    current rootPhi initial(source_storedClassMember(APPEND blocks[current])g rd c)idx y(c_unionTagged(st_core S)c idx y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`stack:source_nest_hole list`;`slot:num`;`h:source_nest_hole`;
    `f:num->kexpr option`;`d:num`;`openDepth:num`]SOURCE_ROOT_FIELD_OPEN_IMAGE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`genEnv:kenv`;`p:source_block_shape`;`tys:kexpr list`;`major:source_target_major`;
   `ctx:source_nest_ctx`;`stack:source_nest_hole list`;`d:num`;`nf:kexpr`;`leafDepth:num`;`leaf:kexpr`;
   `roots:source_pos_tree list`;`f:num->kexpr option`;`openDepth:num`;`field:kexpr`;`tele:kexpr list`;`majDom:kexpr`;
   `walked:kexpr`;`openedVars:kexpr list`;`result:kexpr`]SOURCE_POS_K53_KEY_NAMES) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(MP_TAC o SPECL[`slot:num`;`ty:kexpr`;`source_keyName(source_holeKey h)`;
    `MAP LParam(source_ctxLps ctx)`;`source_ctxParams ctx`] o CONJUNCT2) THEN
   ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC]] THEN
  SUBGOAL_THEN `MEM(source_majorInd major)(source_memberNames p)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME `source_keyName(source_holeKey h)=source_majorInd major`);
     GSYM(ASSUME `source_ctxNames ctx=source_memberNames p`)] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`genEnv:kenv`;`p:source_block_shape`;`source_ctxParams ctx`;
    `ctors:((constant_val#num)list)list`;`rd:source_class_read`;`classes:source_target_major list`;`tys:kexpr list`;
    `tbl:source_nest_ctor_nf list`;`generated:source_target_major list`;`major:source_target_major`]SOURCE_GENERATED_CURRENT_NAME_OWN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `source_storedClassData(APPEND blocks[current])g rd c=current` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_STORED_CLASS_DATA;GSYM(ASSUME `major=source_storedClassMajor g rd c`);
     GSYM(ASSUME `source_keyName(source_holeKey h)=source_majorInd major`)] THEN
    MATCH_MP_TAC SOURCE_STORED_DATUM_FRESH_APPEND THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`priorEnv:kenv`;`priorVal:kname->(kname->num)->V`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[ASSUME `source_lfpNames current=source_ctxNames ctx`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_BLOCK_AMBIENT_ROOT_CHECKED_TAG)))SOURCE_BLOCK_AMBIENT_ROOT_CHECKED_TAG) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC);;
let source_block_ambient_hole_root_checked_tag_theorems=["SOURCE_BLOCK_AMBIENT_HOLE_ROOT_CHECKED_TAG",SOURCE_BLOCK_AMBIENT_HOLE_ROOT_CHECKED_TAG];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BLOCK AMBIENT HOLE ROOT CHECKED TAG VERIFIED] %s\n%!" name)source_block_ambient_hole_root_checked_tag_theorems;;
