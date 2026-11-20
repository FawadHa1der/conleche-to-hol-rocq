(* The upstream K53 renaming obligation, with the rule's variables taken
   from their actual generated opening. Every relocated run is derived. *)
open Con_leche;;
open Source_relocated_recursive_telescope;;
open Source_renamed_k53_shape;;
open Source_renamed_leaf;;
let SOURCE_GENERATED_K53_RENAME = prove
 (`!r env p tys mc n ty0 a xs tail generatedTy b ys result ty ds i k tele leaf field.
   source_openPisAtFvars n ty0 a=SOME(xs,tail) /\
   source_openPisAtFvars n generatedTy b=SOME(ys,result) /\
   source_fvarRange ty0<=a /\ source_fvarRange ty<=a /\ LENGTH(source_majorOpeners mc)<=a /\
   source_stripPis k(source_fvarTypeD(source_getDefault xs i(EBVar 0)))=SOME(tele,leaf) /\
   source_classLeafAt mc leaf /\ source_targetPiDomsWith xs ty=SOME ds /\ source_nthOption ds i=SOME field /\
   source_targetK53 r env p tys mc tele leaf field=INR T ==>
   ?ws teleR leafR usM us params es fieldR.
    source_targetPiDomsWith ys ty0=SOME ws /\
    source_stripPis k(source_getDefault ws i(EBVar 0))=SOME(teleR,leafR) /\
    getAppFn leafR=EConst(source_majorInd mc)usM /\
    source_targetPiDomsWith ys ty=SOME es /\ source_nthOption es i=SOME fieldR /\
    source_eraseFVarTys fieldR=source_eraseFVarTys(source_mkPis teleR
     (mkAppN(EConst(source_majorInd mc)us)(APPEND params(source_drop(source_majorNumParams mc)(getAppArgs leafR))))) /\
    source_nestOcc(source_memberNames p)0 0(mkAppN(EConst(source_majorInd mc)us)params) /\
    source_targetClassMatch r env p tys(source_majorOpeners mc)(source_majorLevels mc)(source_majorArgs mc)us params=INR T /\
    ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=LENGTH(source_majorOpeners mc))params`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i<n` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;SOURCE_TARGET_PI_DOMS_LENGTH;SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`n:num`;`ty0:kexpr`;`a:num`;`xs:kexpr list`;`tail:kexpr`;`generatedTy:kexpr`;`b:num`;
    `ys:kexpr list`;`result:kexpr`;`i:num`;`k:num`;`tele:kexpr list`;`leaf:kexpr`]
    SOURCE_RELOCATED_RECURSIVE_TELESCOPE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ws:kexpr list`(X_CHOOSE_THEN `teleR:kexpr list`(X_CHOOSE_THEN `leafR:kexpr` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`n:num`;`ty0:kexpr`;`a:num`;`xs:kexpr list`;`tail:kexpr`;`generatedTy:kexpr`;`b:num`;
    `ys:kexpr list`;`result:kexpr`;`ty:kexpr`;`ds:kexpr list`;`i:num`;`field:kexpr`]SOURCE_RELOCATED_FIELD_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `es:kexpr list`(X_CHOOSE_THEN `fieldR:kexpr` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`mc:source_target_major`;
    `tele:kexpr list`;`leaf:kexpr`;`field:kexpr`;`a:num`;`b:num`]SOURCE_RENAMED_K53_SHAPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `name:kname`(X_CHOOSE_THEN `us:klevel list`
    (X_CHOOSE_THEN `usM:klevel list`(X_CHOOSE_THEN `params:kexpr list` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `name=source_majorInd mc` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `source_classLeafAt mc leaf` THEN ASM_REWRITE_TAC[SOURCE_CLASS_LEAF_AT];ALL_TAC] THEN
  MP_TAC(SPECL[`leaf:kexpr`;`leafR:kexpr`;`source_moveIndex a b`;`source_majorInd mc`;`usM:klevel list`]
    SOURCE_RENAMED_LEAF_SHAPE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `MAP(source_renameFree(source_moveIndex a b))(source_drop(source_majorNumParams mc)(getAppArgs leaf))=
    MAP source_eraseFVarTys(source_drop(source_majorNumParams mc)(getAppArgs leafR))` ASSUME_TAC THENL
   [MP_TAC(AP_TERM `source_drop(source_majorNumParams mc):kexpr list->kexpr list`
     (ASSUME `MAP(source_renameFree(source_moveIndex a b))(getAppArgs leaf)=MAP source_eraseFVarTys(getAppArgs leafR)`)) THEN
    REWRITE_TAC[SOURCE_DROP_MAP];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`ws:kexpr list`;`teleR:kexpr list`;`leafR:kexpr`;`usM:klevel list`;`us:klevel list`;
    `params:kexpr list`;`es:kexpr list`;`fieldR:kexpr`] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOURCE_ERASE_MK_PIS;SOURCE_ERASE_MKAPPN;MAP_APPEND;SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS]);;
let source_generated_k53_rename_theorems=["SOURCE_GENERATED_K53_RENAME",SOURCE_GENERATED_K53_RENAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED K53 RENAME VERIFIED] %s\n%!" name)source_generated_k53_rename_theorems;;
