(* K.53' is an exact erased field-telescope equation, carrying the
   executed targetClassMatch and the source's member-occurrence guard. *)
open Con_leche;;
open Source_target_k53_run;;
open Source_closed_field_telescope;;
open Source_checked_return_prefix;;
open Source_former_parameters;;
let SOURCE_K53_ERASED_FIELD = prove
 (`!teleW leafW f tele np majDom n us.
   source_stripPis(LENGTH tele)f=SOME(teleW,leafW) /\
   MAP source_eraseFVarTys teleW=MAP source_eraseFVarTys tele /\
   getAppFn leafW=EConst n us /\
   MAP source_eraseFVarTys(source_drop np(getAppArgs leafW))=
    MAP source_eraseFVarTys(source_drop np(getAppArgs majDom)) ==>
   source_eraseFVarTys f=source_eraseFVarTys(source_mkPis tele
    (mkAppN(EConst n us)(APPEND(source_take np(getAppArgs leafW))(source_drop np(getAppArgs majDom)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `f=source_mkPis teleW leafW` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_STRIP_PIS_REBUILD];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_ERASE_MK_PIS] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `leafW=mkAppN(EConst n us)(getAppArgs leafW)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MKAPPN_GETAPP];ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ASSUME `leafW=mkAppN(EConst n us)(getAppArgs leafW)`] THEN
  REWRITE_TAC[SOURCE_ERASE_MKAPPN;MAP_APPEND] THEN
  MP_TAC(AP_TERM `MAP source_eraseFVarTys`
    (ISPECL[`getAppArgs leafW`;`np:num`]SOURCE_TAKE_DROP)) THEN
  ASM_REWRITE_TAC[MAP_APPEND] THEN MESON_TAC[]);;
let SOURCE_TARGET_K53_SHAPE = prove
 (`!r env p tys mc tele majDom f.
   source_targetK53 r env p tys mc tele majDom f=INR T ==>
   ?n us usM params.
    getAppFn majDom=EConst n usM /\
    source_eraseFVarTys f=source_eraseFVarTys(source_mkPis tele
      (mkAppN(EConst n us)(APPEND params(source_drop(source_majorNumParams mc)(getAppArgs majDom))))) /\
    source_nestOcc(source_memberNames p)0 0(mkAppN(EConst n us)params) /\
    source_targetClassMatch r env p tys(source_majorOpeners mc)(source_majorLevels mc)(source_majorArgs mc)us params=INR T`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`mc:source_target_major`;
    `tele:kexpr list`;`majDom:kexpr`;`f:kexpr`]SOURCE_TARGET_K53_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `teleW:kexpr list`(X_CHOOSE_THEN `leafW:kexpr`
    (X_CHOOSE_THEN `n:kname`(X_CHOOSE_THEN `us:klevel list`(X_CHOOSE_THEN `usM:klevel list` STRIP_ASSUME_TAC))))) THEN
  MAP_EVERY EXISTS_TAC[`n:kname`;`us:klevel list`;`usM:klevel list`;`source_take(source_majorNumParams mc)(getAppArgs leafW)`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_K53_ERASED_FIELD THEN EXISTS_TAC `teleW:kexpr list` THEN ASM_REWRITE_TAC[]);;
let source_target_k53_shape_theorems=[
 "SOURCE_K53_ERASED_FIELD",SOURCE_K53_ERASED_FIELD;
 "SOURCE_TARGET_K53_SHAPE",SOURCE_TARGET_K53_SHAPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE TARGET K53 SHAPE VERIFIED] %s\n%!" name)source_target_k53_shape_theorems;;
