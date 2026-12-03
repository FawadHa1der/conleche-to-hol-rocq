(* The actual ihParts result indices are exactly the restored positivity
   leaf suffix, following the shared K53 opening rather than an arity proxy. *)
open Con_leche;;
open Source_class_generate;;
open Source_k53_opened_indices;;
open Source_restored_call_indices;;
open Source_return_names;;
let SOURCE_IH_RESTORED_RESULT_SHAPE = prove
 (`!g t k walked d ys indices tele rawLeaf params name us rawName rawLevels field actual f leaf.
   source_ihParts g t k walked d=SOME(ys,indices) /\
   source_stripPis k walked=SOME(tele,rawLeaf) /\ getAppFn rawLeaf=EConst rawName rawLevels /\
   ALL(\e. source_bvarBound e=0)params /\
   source_eraseFVarTys field=source_eraseFVarTys(source_mkPis tele
    (mkAppN(EConst name us)(APPEND params
     (source_drop(source_majorNumParams(source_getDefault(source_genClasses g)t source_defaultMajor))(getAppArgs rawLeaf))))) /\
   source_instPisWith ys field=SOME actual /\
   source_eraseFVarTys actual=source_eraseFVarTys(source_replaceFVars f leaf) ==>
   source_eraseFVarTys(source_replaceFVars f leaf)=mkAppN(EConst name us)
    (APPEND(MAP source_eraseFVarTys params)(MAP source_eraseFVarTys indices))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_ihParts g t k walked d=SOME(ys,indices)` THEN
  REWRITE_TAC[SOURCE_IH_PARTS;SOURCE_OPTION_BIND_SOME;EXISTS_PAIR_THM;FST;SND;injectivity "option";PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `opened:kexpr list`(X_CHOOSE_THEN `result:kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_openPisAtFvars k walked d=SOME(ys,result)` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`k:num`;`walked:kexpr`;`tele:kexpr list`;`rawLeaf:kexpr`;`field:kexpr`;`params:kexpr list`;
    `source_majorNumParams(source_getDefault(source_genClasses g)t source_defaultMajor)`;
    `name:kname`;`us:klevel list`;`rawName:kname`;`rawLevels:klevel list`;`d:num`;`ys:kexpr list`;
    `result:kexpr`;`actual:kexpr`]SOURCE_K53_OPENED_RESULT_SHAPE) THEN
  ASM_REWRITE_TAC[SOURCE_DROP_MAP] THEN ASM_MESON_TAC[]);;
let SOURCE_IH_RESTORED_INDEX_VALUES = prove
 (`!S cval env phi rho depth g t k walked d ys indices tele rawLeaf params name us rawName rawLevels field actual f leaf.
   source_ihParts g t k walked d=SOME(ys,indices) /\
   source_stripPis k walked=SOME(tele,rawLeaf) /\ getAppFn rawLeaf=EConst rawName rawLevels /\
   ALL(\e. source_bvarBound e=0)params /\
   source_eraseFVarTys field=source_eraseFVarTys(source_mkPis tele
    (mkAppN(EConst name us)(APPEND params
     (source_drop(source_majorNumParams(source_getDefault(source_genClasses g)t source_defaultMajor))(getAppArgs rawLeaf))))) /\
   source_instPisWith ys field=SOME actual /\
   source_eraseFVarTys actual=source_eraseFVarTys(source_replaceFVars f leaf) ==>
   MAP(\a. interp S cval env(source_readAt depth a)phi rho)indices=
   MAP(\a. interp S cval env(source_readAt depth a)phi rho)
    (source_drop(LENGTH params)(getAppArgs(source_replaceFVars f leaf)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC SOURCE_RESTORED_CALL_INDEX_VALUES THEN
  MAP_EVERY EXISTS_TAC[`name:kname`;`us:klevel list`] THEN
  MATCH_MP_TAC SOURCE_IH_RESTORED_RESULT_SHAPE THEN
  MAP_EVERY EXISTS_TAC[`g:source_class_gen`;`t:num`;`k:num`;`walked:kexpr`;`d:num`;`ys:kexpr list`;
    `tele:kexpr list`;`rawLeaf:kexpr`;`rawName:kname`;`rawLevels:klevel list`;`field:kexpr`;`actual:kexpr`] THEN
  ASM_REWRITE_TAC[]);;
let source_ih_restored_indices_theorems=[
 "SOURCE_IH_RESTORED_RESULT_SHAPE",SOURCE_IH_RESTORED_RESULT_SHAPE;
 "SOURCE_IH_RESTORED_INDEX_VALUES",SOURCE_IH_RESTORED_INDEX_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE IH RESTORED INDICES VERIFIED] %s\n%!" name)source_ih_restored_indices_theorems;;
