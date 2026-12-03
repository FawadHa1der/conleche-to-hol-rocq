(* K53's executed root-name occurrence excludes the ordinary positivity
   leaf after exact restoration and generated-variable relocation. *)
open Con_leche;;
open Source_positivity_scoped_leaf;;
open Source_positivity_leaf_occurrence;;
open Source_positivity_restored_leaf_head;;
open Source_restored_product_arity;;
open Source_k53_leaf_arity;;
open Source_field_open_images;;
let SOURCE_POS_GENERATED_ACTIVE_LEAF = prove
 (`!ctx prog hi fd d nf leafDepth leaf field tele tail.
   source_posScopedPath ctx prog d nf leafDepth leaf /\ source_hiAt ctx(LENGTH prog)<=hi /\
   source_eraseFVarTys field=
    source_eraseFVarTys(source_replaceFVars(source_fieldOpenImages(source_nestHoleImg ctx prog)hi fd)nf) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_mkPis tele tail) /\
   source_nestOcc(source_ctxNames ctx)0 0 tail ==>
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))leaf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nestOcc(source_ctxNames ctx)0 0(source_mkPis tele tail)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NAMED_OCC_TELESCOPE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestOcc(source_ctxNames ctx)0 0
    (source_replaceFVars(source_fieldOpenImages(source_nestHoleImg ctx prog)hi fd)nf)` ASSUME_TAC THENL
   [MP_TAC(AP_TERM `\e:kexpr. source_nestOcc(source_ctxNames ctx)0 0 e`
      (TRANS(SYM(ASSUME `source_eraseFVarTys field=
        source_eraseFVarTys(source_replaceFVars(source_fieldOpenImages(source_nestHoleImg ctx prog)hi fd)nf)`))
       (ASSUME `source_eraseFVarTys field=source_eraseFVarTys(source_mkPis tele tail)`))) THEN
    ASM_REWRITE_TAC[SOURCE_NAMED_OCC_ERASE];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestOcc(source_ctxNames ctx)0 0(source_replaceFVars(source_nestHoleImg ctx prog)nf)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`nf:kexpr`;`source_nestHoleImg ctx prog`;`hi:num`;`fd:num`;`source_ctxNames ctx`]
      SOURCE_NAMED_OCC_FIELD_IMAGES) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_NEST_HOLE_IMG_OUTSIDE THEN ASM_MESON_TAC[LE_TRANS];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_POS_RESTORED_LEAF_OCCURS THEN MAP_EVERY EXISTS_TAC[`d:num`;`nf:kexpr`;`leafDepth:num`] THEN
  ASM_MESON_TAC[SOURCE_POS_SCOPED_PATH_FRAME]);;
let SOURCE_FIELD_OPEN_HOLE_AGREEMENT = prove
 (`!ctx prog hi dt. source_hiAt ctx(LENGTH prog)<=hi ==>
   !i. i<source_hiAt ctx(LENGTH prog) ==>
    source_fieldOpenImages(source_nestHoleImg ctx prog)hi dt i=source_nestHoleImg ctx prog i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `i<hi` ASSUME_TAC THENL [ASM_MESON_TAC[LTE_TRANS];ASM_REWRITE_TAC[SOURCE_FIELD_OPEN_IMAGES]]);;
let source_positivity_generated_active_leaf_theorems=[
 "SOURCE_POS_GENERATED_ACTIVE_LEAF",SOURCE_POS_GENERATED_ACTIVE_LEAF;
 "SOURCE_FIELD_OPEN_HOLE_AGREEMENT",SOURCE_FIELD_OPEN_HOLE_AGREEMENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY GENERATED ACTIVE LEAF VERIFIED] %s\n%!" name)source_positivity_generated_active_leaf_theorems;;
