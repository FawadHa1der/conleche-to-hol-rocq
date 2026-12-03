(* The successful K.53 check itself supplies the comparison used after
   opening the recursive telescope and restoring the actual positivity
   leaf. The compared prefix is obtained from that restored expression. *)
open Con_leche;;
open Source_return_names;;
open Source_target_k53_shape;;
open Source_target_parameter_bounds;;
open Source_k53_opened_indices;;
open Source_restored_key_comparison;;
let SOURCE_K53_OPENED_CLASS_MATCH = prove
 (`!r env p tys major tele majDom field walked dt ys result actual restored.
   source_targetK53 r env p tys major tele majDom field=INR T /\
   source_stripPis(LENGTH tele)walked=SOME(tele,majDom) /\
   source_openPisAtFvars(LENGTH tele)walked dt=SOME(ys,result) /\
   source_instPisWith ys field=SOME actual /\ source_eraseFVarTys actual=source_eraseFVarTys restored ==>
   ?name levels majorLevels params.
    getAppFn majDom=EConst name majorLevels /\
    source_eraseFVarTys restored=mkAppN(EConst name levels)
     (APPEND(MAP source_eraseFVarTys params)
      (MAP source_eraseFVarTys(source_drop(source_majorNumParams major)(getAppArgs result)))) /\
    source_targetClassMatch r env p tys(source_majorOpeners major)(source_majorLevels major)(source_majorArgs major)
     levels params=INR T /\
    source_targetClassMatch r env p tys(source_majorOpeners major)(source_majorLevels major)(source_majorArgs major)
     levels(source_take(LENGTH params)(getAppArgs restored))=INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`major:source_target_major`;
   `tele:kexpr list`;`majDom:kexpr`;`field:kexpr`]SOURCE_TARGET_K53_SHAPE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `name:kname`(X_CHOOSE_THEN `levels:klevel list`
   (X_CHOOSE_THEN `majorLevels:klevel list`(X_CHOOSE_THEN `params:kexpr list` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `ALL(\e. source_bvarBound e=0)(params:kexpr list)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`source_majorOpeners major`;
     `source_majorLevels major`;`source_majorArgs major`;`levels:klevel list`;`params:kexpr list`]
     SOURCE_TARGET_CLASS_PARAMETER_BOUNDS) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `source_eraseFVarTys restored=mkAppN(EConst name levels)
    (APPEND(MAP source_eraseFVarTys params)
     (MAP source_eraseFVarTys(source_drop(source_majorNumParams major)(getAppArgs result))))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`LENGTH(tele:kexpr list)`;`walked:kexpr`;`tele:kexpr list`;`majDom:kexpr`;`field:kexpr`;
     `params:kexpr list`;`source_majorNumParams major`;`name:kname`;`levels:klevel list`;`name:kname`;
     `majorLevels:klevel list`;`dt:num`;`ys:kexpr list`;`result:kexpr`;`actual:kexpr`]SOURCE_K53_OPENED_RESULT_SHAPE) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    REWRITE_TAC[SOURCE_DROP_MAP;ASSUME `source_eraseFVarTys actual=source_eraseFVarTys restored`];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`name:kname`;`levels:klevel list`;`majorLevels:klevel list`;`params:kexpr list`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC SOURCE_RESTORED_PARAMETER_MATCH THEN MAP_EVERY EXISTS_TAC
   [`name:kname`;`source_drop(source_majorNumParams major)(getAppArgs result)`] THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_k53_opened_class_match_theorems=["SOURCE_K53_OPENED_CLASS_MATCH",SOURCE_K53_OPENED_CLASS_MATCH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE K53 OPENED CLASS MATCH VERIFIED] %s\n%!" name)source_k53_opened_class_match_theorems;;
