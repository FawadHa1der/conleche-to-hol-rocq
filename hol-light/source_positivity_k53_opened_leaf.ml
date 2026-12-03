(* The generated K53 recursive telescope opens to the exact selected
   positivity leaf, with its actual fresh argument variables. *)
open Con_leche;;
open Source_positivity_path_count;;
open Source_positivity_path_opening;;
open Source_positivity_scoped_leaf;;
open Source_positivity_restored_leaf_head;;
open Source_field_open_images;;
open Source_canonical_erasure;;
open Source_opened_placeholders;;
let SOURCE_POS_K53_OPENED_LEAF = prove
 (`!ctx prog d nf leafDepth leaf roots f dt field tele tail n us walked ys result.
   source_posScopedPath ctx prog d nf leafDepth leaf /\ source_posFieldLeaf ctx prog leaf roots /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))leaf /\
   source_hiAt ctx(LENGTH prog)<=d /\
   (!i h. f i=SOME h ==> source_bvarBound h=0) /\
   (!i. i<source_hiAt ctx(LENGTH prog) ==> f i=source_nestHoleImg ctx prog i) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars f nf) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_mkPis tele tail) /\ getAppFn tail=EConst n us /\
   source_openPisAtFvars(LENGTH tele)walked dt=SOME(ys,result) ==>
   ?name levels actual.
    getAppFn(source_replaceFVars(source_fieldOpenImages f d dt)leaf)=EConst name levels /\
    leafDepth=d+LENGTH tele /\ source_instPisWith ys field=SOME actual /\
    source_eraseFVarTys actual=source_eraseFVarTys(source_replaceFVars(source_fieldOpenImages f d dt)leaf)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i h. source_fieldOpenImages f d dt i=SOME h ==> source_bvarBound h=0` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FIELD_OPEN_IMAGES_CLOSED THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_replaceFVars(source_fieldOpenImages f d dt)nf=source_replaceFVars f nf` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FIELD_OPEN_IMAGES_BELOW THEN ASM_MESON_TAC[SOURCE_POS_SCOPED_PATH_FRAME;SOURCE_FRAME;SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
  SUBGOAL_THEN `?name levels. getAppFn(source_replaceFVars(source_fieldOpenImages f d dt)leaf)=EConst name levels`
    (X_CHOOSE_THEN `name:kname`(X_CHOOSE_THEN `levels:klevel list` ASSUME_TAC)) THENL
   [MATCH_MP_TAC SOURCE_POS_ACTIVE_LEAF_NAMED_HEAD THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`roots:source_pos_tree list`] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN SUBGOAL_THEN `i<d` ASSUME_TAC THENL
     [ASM_MESON_TAC[LTE_TRANS];ASM_SIMP_TAC[SOURCE_FIELD_OPEN_IMAGES]];ALL_TAC] THEN
  SUBGOAL_THEN `source_eraseFVarTys(source_replaceFVars f nf)=source_eraseFVarTys(source_mkPis tele tail)` ASSUME_TAC THENL
   [ACCEPT_TAC(TRANS(SYM(ASSUME `source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars f nf)`))
     (ASSUME `source_eraseFVarTys field=source_eraseFVarTys(source_mkPis tele tail)`));ALL_TAC] THEN
  SUBGOAL_THEN `leafDepth=d+LENGTH(tele:kexpr list)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`d:num`;`nf:kexpr`;`leafDepth:num`;`leaf:kexpr`;
      `source_fieldOpenImages f d dt`;`dt:num`;`name:kname`;`levels:klevel list`;`field:kexpr`;`tele:kexpr list`;`tail:kexpr`;
      `n:kname`;`us:klevel list`]SOURCE_POS_K53_PATH_COUNT) THEN ASM_REWRITE_TAC[SOURCE_FIELD_OPEN_IMAGES_FRESH];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`d:num`;`nf:kexpr`;`leafDepth:num`;`leaf:kexpr`]
    SOURCE_POS_SCOPED_PATH_OPENING) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL[`source_fieldOpenImages f d dt`;`dt:num`]) THEN
  ASM_REWRITE_TAC[SOURCE_FIELD_OPEN_IMAGES_FRESH] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num`(X_CHOOSE_THEN `ds:kexpr list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `k=LENGTH(tele:kexpr list)` SUBST_ALL_TAC THENL
   [MP_TAC(ASSUME `d+LENGTH(tele:kexpr list)=d+k`) THEN
    REWRITE_TAC[EQ_ADD_LCANCEL] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `MAP source_eraseFVarTys ys=source_openPhs(LENGTH(tele:kexpr list))dt` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_ERASED_VARIABLES];ALL_TAC] THEN
  SUBGOAL_THEN `source_optionMap source_eraseFVarTys(source_instPisWith ys field)=
    SOME(source_eraseFVarTys(source_replaceFVars(source_fieldOpenImages f d dt)leaf))` MP_TAC THENL
   [REWRITE_TAC[SOURCE_ERASE_SPECIALIZE] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL[`source_openPhs(LENGTH(tele:kexpr list))dt`;`source_replaceFVars(source_fieldOpenImages f d dt)nf`]
      SOURCE_ERASE_SPECIALIZE) THEN ASM_REWRITE_TAC[SOURCE_OPEN_PHS_ERASE;SOURCE_OPTION_MAP] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_OPTION_MAP_SOME] THEN
    DISCH_THEN(X_CHOOSE_THEN `actual:kexpr` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC[`name:kname`;`levels:klevel list`;`actual:kexpr`] THEN ASM_REWRITE_TAC[]]);;
let source_positivity_k53_opened_leaf_theorems=["SOURCE_POS_K53_OPENED_LEAF",SOURCE_POS_K53_OPENED_LEAF];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY K53 OPENED LEAF VERIFIED] %s\n%!" name)source_positivity_k53_opened_leaf_theorems;;
