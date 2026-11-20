(* Transport the executed K53 equation. Its parameter expressions are
   fixed by the bounds checked by targetClassMatch itself. *)
open Con_leche;;
open Source_target_k53_shape;;
open Source_target_parameter_bounds;;
open Source_renamed_telescope;;
let SOURCE_RENAMED_K53_SHAPE = prove
 (`!r env p tys mc tele major field a b.
   source_targetK53 r env p tys mc tele major field=INR T /\ LENGTH(source_majorOpeners mc)<=a ==>
   ?n us usM params.
    getAppFn major=EConst n usM /\
    source_renameFree(source_moveIndex a b)field=
     source_mkPis(MAP(source_renameFree(source_moveIndex a b))tele)
      (mkAppN(EConst n us)(APPEND(MAP source_eraseFVarTys params)
       (MAP(source_renameFree(source_moveIndex a b))(source_drop(source_majorNumParams mc)(getAppArgs major))))) /\
    source_nestOcc(source_memberNames p)0 0(mkAppN(EConst n us)params) /\
    source_targetClassMatch r env p tys(source_majorOpeners mc)(source_majorLevels mc)(source_majorArgs mc)us params=INR T /\
    ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=LENGTH(source_majorOpeners mc))params`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`mc:source_target_major`;
    `tele:kexpr list`;`major:kexpr`;`field:kexpr`]SOURCE_TARGET_K53_SHAPE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:kname`(X_CHOOSE_THEN `us:klevel list`(X_CHOOSE_THEN `usM:klevel list`
    (X_CHOOSE_THEN `params:kexpr list` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `MAP(source_renameFree(source_moveIndex a b))params=MAP source_eraseFVarTys params` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_TARGET_CLASS_PARAMETERS_RENAMED THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;
     `source_majorOpeners mc`;`source_majorLevels mc`;`source_majorArgs mc`;`us:klevel list`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`n:kname`;`us:klevel list`;`usM:klevel list`;`params:kexpr list`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(AP_TERM `source_renameFree(source_moveIndex a b)`
     (ASSUME `source_eraseFVarTys field=source_eraseFVarTys(source_mkPis tele
       (mkAppN(EConst n us)(APPEND params(source_drop(source_majorNumParams mc)(getAppArgs major)))))`)) THEN
    ASM_REWRITE_TAC[SOURCE_RENAME_FREE_ERASE;SOURCE_RENAME_FREE_MK_PIS;SOURCE_RENAME_FREE_APP;
      SOURCE_RENAME_FREE_CLAUSES;MAP_APPEND];
    MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;
      `source_majorOpeners mc`;`source_majorLevels mc`;`source_majorArgs mc`;`us:klevel list`;`params:kexpr list`]
      SOURCE_TARGET_CLASS_PARAMETER_BOUNDS) THEN ASM_REWRITE_TAC[]]);;
let source_renamed_k53_shape_theorems=["SOURCE_RENAMED_K53_SHAPE",SOURCE_RENAMED_K53_SHAPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RENAMED K53 SHAPE VERIFIED] %s\n%!" name)source_renamed_k53_shape_theorems;;
