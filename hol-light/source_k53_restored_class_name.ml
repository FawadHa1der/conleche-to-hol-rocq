(* The classifier's recorded head guard identifies the restored callee's
   actual name, separately from the level/parameter comparison. *)
open Con_leche;;
open Source_k53_opened_class_match;;
open Source_class_fields;;
open Source_erased_return_shape;;
open Source_nest_syntax;;
open Source_target_params;;
open Source_canonical_return_head;;
let SOURCE_K53_RESTORED_CLASS_NAME = prove
 (`!r env p tys major tele majDom field walked dt ys result actual restored name levels.
   source_targetK53 r env p tys major tele majDom field=INR T /\ source_classLeafAt major majDom /\
   source_stripPis(LENGTH tele)walked=SOME(tele,majDom) /\
   source_openPisAtFvars(LENGTH tele)walked dt=SOME(ys,result) /\
   source_instPisWith ys field=SOME actual /\ source_eraseFVarTys actual=source_eraseFVarTys restored /\
   getAppFn restored=EConst name levels ==>
   name=source_majorInd major`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`major:source_target_major`;
    `tele:kexpr list`;`majDom:kexpr`;`field:kexpr`;`walked:kexpr`;`dt:num`;`ys:kexpr list`;`result:kexpr`;
    `actual:kexpr`;`restored:kexpr`]SOURCE_K53_OPENED_CLASS_MATCH) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(X_CHOOSE_THEN `head:kname`(X_CHOOSE_THEN `headLevels:klevel list`
    (X_CHOOSE_THEN `majorLevels:klevel list`(X_CHOOSE_THEN `params:kexpr list` STRIP_ASSUME_TAC))))] THEN
  SUBGOAL_THEN `(name:kname)=head` ASSUME_TAC THENL
   [MP_TAC(AP_TERM `getAppFn`(ASSUME
     `source_eraseFVarTys restored=mkAppN(EConst head headLevels)
      (APPEND(MAP source_eraseFVarTys params)
       (MAP source_eraseFVarTys(source_drop(source_majorNumParams major)(getAppArgs result))))`)) THEN
    ASM_REWRITE_TAC[SOURCE_ERASE_APP_HEAD;SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;
      SOURCE_MKAPPN_HEAD;getAppFn;injectivity "kexpr"] THEN SIMP_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `source_classLeafAt major majDom` THEN
  ASM_REWRITE_TAC[SOURCE_CLASS_LEAF_AT]);;
let source_k53_restored_class_name_theorems=["SOURCE_K53_RESTORED_CLASS_NAME",SOURCE_K53_RESTORED_CLASS_NAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE K53 RESTORED CLASS NAME VERIFIED] %s\n%!" name)source_k53_restored_class_name_theorems;;
