(* The generated type stage checks every stored name at the constructor
   environment. The rule loop retains those names, including its actual
   truncation behaviour. Stored records are all built before any push. *)
open Con_leche;;
open Source_actual_cached_fresh_formers;;
open Source_actual_cached_rec_types;;
open Source_actual_cached_gen_rec;;
open Source_actual_cached_rule_checks;;
open Source_actual_cached_rule_overlay;;
open Source_actual_cached_rec_store;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_cached_install_guards;;
open Source_indexed_env;;
open Source_indexed_push_chain;;
open Source_indexed_guarded_pushes;;
open Source_rec_names;;
open Source_rec_names_accepted;;
open Source_block_shape;;
open Source_table_records;;
open Source_declaration_checks;;
let SOURCE_ACTUAL_CACHED_CLASS_REC_TY_FRESH = prove
 (`!fuel mode exclusive key fe g k rc cvi c st cvg next.
   source_actualCachedClassRecTyOk fuel mode exclusive key fe g k rc cvi c st=INR(cvg,next) ==>
   cv_name cvg=cv_name(source_rs_cvR rc) /\ source_indexedFind fe(cv_name cvg)=NONE`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_CLASS_REC_TY_OK;SOURCE_CACHED_BIND_RUN;
    SOURCE_CACHED_PURE_RUN;LET_DEF;LET_END_DEF] THEN
  MESON_TAC[SOURCE_ACTUAL_CACHED_CLASS_CONST_SUCCESS;SOURCE_ACTUAL_CACHED_CONSTANT_FRESH;cv_name]);;
let SOURCE_ACTUAL_CACHED_CLASS_REC_TYS_FRESH = prove
 (`!rcs fuel mode exclusive key fe g k cvs cs st gens next.
   source_actualCachedClassRecTysOk rcs fuel mode exclusive key fe g k cvs cs st=INR(gens,next) ==>
   MAP cv_name gens=MAP(\rc.cv_name(source_rs_cvR rc))rcs /\
   ALL(\cv.source_indexedFind fe(cv_name cv)=NONE)gens`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_CLASS_REC_TYS_OK;SOURCE_CACHED_PURE_RUN] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[MAP;ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `cvs:constant_val list`(cases "list")) THEN
  STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_CLASS_REC_TYS_OK;SOURCE_CACHED_THROW_NO_RUN;
    SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
  ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASS_REC_TY_FRESH;MAP;ALL]);;
let SOURCE_ACTUAL_CACHED_RECS_RULES_NAMES = prove
 (`!cvs fuel mode exclusive key feT feR g recOf cs st rows next.
   source_actualCachedClassRecsRulesOk cvs fuel mode exclusive key feT feR g recOf cs st=INR(rows,next) ==>
   MAP(\row.cv_name(FST row))rows=MAP(\q.cv_name(FST q))(source_zip cvs cs)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_CLASS_RECS_RULES_OK;SOURCE_CACHED_PURE_RUN] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[MAP;SOURCE_ZIP];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_CLASS_RECS_RULES_OK;SOURCE_CACHED_BIND_RUN;
    SOURCE_CACHED_PURE_RUN] THEN ASM_MESON_TAC[MAP;SOURCE_ZIP;FST]);;
let SOURCE_ACTUAL_CACHED_GEN_REC_FRESH = prove
 (`!fuel mode exclusive key fe p nested params tbl rd ms cvs block st rows next.
   source_actualCachedGenRecCheck fuel mode exclusive key fe p nested params tbl rd ms cvs block st=
    INR(rows,next) ==>
   source_nameNodup(MAP(\row.cv_name(FST row))rows) /\
   ALL(\row.source_indexedFind fe(cv_name(FST row))=NONE)rows`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?pin g stream gens middle classes afterTypes afterFlush afterRules.
   source_targetRecPins p block=INR pin /\
   source_actualCachedClassRecTysOk(source_bs_recs p)fuel mode exclusive key fe g
    (source_blockK p)stream classes middle=INR(gens,afterTypes) /\
   source_actualCachedClassRecsRulesOk gens fuel mode exclusive key fe
    (source_indexedClassFeROverlay p(source_genClasses g)gens classes fe)g
    (source_classRecOf classes gens)classes afterFlush=INR(rows,afterRules)`
    (X_CHOOSE_THEN `pin:bool`(X_CHOOSE_THEN `g:source_class_gen`
     (X_CHOOSE_THEN `stream:constant_val list`(X_CHOOSE_THEN `gens:constant_val list`
      (X_CHOOSE_THEN `middle:source_cached_state`(X_CHOOSE_THEN `classes:num list`
       (X_CHOOSE_THEN `afterTypes:source_cached_state`(X_CHOOSE_THEN `afterFlush:source_cached_state`
        (X_CHOOSE_THEN `afterRules:source_cached_state` STRIP_ASSUME_TAC))))))))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_GEN_REC_CHECK;SOURCE_ACTUAL_CACHED_RULE_TAIL;
     SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_LIFT_RUN;SOURCE_CACHED_PURE_RUN;LET_DEF;LET_END_DEF];ALL_TAC] THEN
  SUBGOAL_THEN `MAP cv_name gens=MAP(\rc.cv_name(source_rs_cvR rc))(source_bs_recs p) /\
   ALL(\cv.source_indexedFind fe(cv_name cv)=NONE)gens` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASS_REC_TYS_FRESH];ALL_TAC] THEN
  SUBGOAL_THEN `source_nameNodup(MAP cv_name gens)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_TARGET_REC_PINS_STATIC];ALL_TAC] THEN
  SUBGOAL_THEN `MAP(\row.cv_name(FST row))rows=
   MAP(\q.cv_name(FST q))(source_zip gens classes)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_RECS_RULES_NAMES];ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_ZIPPED_NAMES_NODUP];
    REWRITE_TAC[ALL_MEM] THEN
    ASM_MESON_TAC[SOURCE_ZIPPED_NAMES_SUBSET;ALL_MEM;MEM_MAP]]);;
let SOURCE_BLOCK_REC_INFOS_TF_NAMES = prove
 (`!rows find p i.MAP ci_name(source_blockRecInfosTF rows find p i)=
   MAP(\row.cv_name(FST row))rows`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_BLOCK_REC_INFOS_TF;MAP;ci_name;toConstantVal]);;
let SOURCE_ACTUAL_CACHED_STORED_RECS_FRESH = prove
 (`!fuel mode exclusive key before fe p nested params tbl rd ms cvs block st rows next.
   source_indexedPushChain before fe /\
   source_actualCachedGenRecCheck fuel mode exclusive key fe p nested params tbl rd ms cvs block st=
    INR(rows,next) ==>
   source_indexedPushChain before
    (source_indexedPushAll(source_blockRecInfosTF rows(source_indexedFind fe)p 0)fe)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_INDEXED_CHAIN_PUSH_ALL THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_FRESH_NAMES;SOURCE_BLOCK_REC_INFOS_TF_NAMES] THEN
  ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_GEN_REC_FRESH;SOURCE_INDEXED_CHAIN_FIND;ALL_MAP;o_DEF;ALL_MEM]);;
let source_actual_cached_fresh_recursors_theorems=[
 "SOURCE_ACTUAL_CACHED_CLASS_REC_TY_FRESH",SOURCE_ACTUAL_CACHED_CLASS_REC_TY_FRESH;
 "SOURCE_ACTUAL_CACHED_CLASS_REC_TYS_FRESH",SOURCE_ACTUAL_CACHED_CLASS_REC_TYS_FRESH;
 "SOURCE_ACTUAL_CACHED_RECS_RULES_NAMES",SOURCE_ACTUAL_CACHED_RECS_RULES_NAMES;
 "SOURCE_ACTUAL_CACHED_GEN_REC_FRESH",SOURCE_ACTUAL_CACHED_GEN_REC_FRESH;
 "SOURCE_BLOCK_REC_INFOS_TF_NAMES",SOURCE_BLOCK_REC_INFOS_TF_NAMES;
 "SOURCE_ACTUAL_CACHED_STORED_RECS_FRESH",SOURCE_ACTUAL_CACHED_STORED_RECS_FRESH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED FRESH RECURSORS VERIFIED] %s\n%!" name)source_actual_cached_fresh_recursors_theorems;;
