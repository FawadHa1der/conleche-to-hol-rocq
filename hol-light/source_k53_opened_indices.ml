(* The generated IH result suffix is the exact erased suffix of the
   opened K53 record field, before any semantic interpretation. *)
open Con_leche;;
open Source_k53_specialized_indices;;
open Source_canonical_erasure;;
open Source_erased_return_shape;;
open Source_closed_field_telescope;;
open Source_checked_return_prefix;;
open Source_reading_bounds;;
open Source_parameter_specialization;;
let SOURCE_K53_OPENED_RESULT_SHAPE = prove
 (`!k walked tele leaf field params np name us leafName leafLevels d ys result actual.
   source_stripPis k walked=SOME(tele,leaf) /\ getAppFn leaf=EConst leafName leafLevels /\
   ALL(\e. source_bvarBound e=0)params /\
   source_eraseFVarTys field=source_eraseFVarTys(source_mkPis tele
     (mkAppN(EConst name us)(APPEND params(source_drop np(getAppArgs leaf))))) /\
   source_openPisAtFvars k walked d=SOME(ys,result) /\ source_instPisWith ys field=SOME actual ==>
   source_eraseFVarTys actual=mkAppN(EConst name us)
    (APPEND(MAP source_eraseFVarTys params)(source_drop np(MAP source_eraseFVarTys(getAppArgs result))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(tele:kexpr list)=k /\ source_mkPis tele leaf=walked` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_STRIP_PIS_REBUILD];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(ys:kexpr list)=k /\ source_instPisWith ys walked=SOME result` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH;SOURCE_OPEN_PIS_SPECIALIZE];ALL_TAC] THEN
  SUBGOAL_THEN `source_instPisWith(MAP source_eraseFVarTys ys)
    (source_mkPis(MAP source_eraseFVarTys tele)(source_eraseFVarTys leaf))=SOME(source_eraseFVarTys result)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ys:kexpr list`;`source_mkPis tele leaf`]SOURCE_ERASE_SPECIALIZE) THEN
    ASM_REWRITE_TAC[SOURCE_ERASE_MK_PIS;SOURCE_OPTION_MAP] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_instPisWith(MAP source_eraseFVarTys ys)
    (source_mkPis(MAP source_eraseFVarTys tele)
      (mkAppN(EConst name us)(APPEND(MAP source_eraseFVarTys params)
       (source_drop np(getAppArgs(source_eraseFVarTys leaf))))))=SOME(source_eraseFVarTys actual)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ys:kexpr list`;`field:kexpr`]SOURCE_ERASE_SPECIALIZE) THEN
    ASM_REWRITE_TAC[SOURCE_ERASE_MK_PIS;SOURCE_ERASE_MKAPPN;MAP_APPEND;SOURCE_DROP_MAP;
      SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_OPTION_MAP;SOURCE_ERASE_APP_ARGS] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`MAP source_eraseFVarTys ys`;`MAP source_eraseFVarTys tele`;`source_eraseFVarTys leaf`;
    `source_eraseFVarTys result`;`source_eraseFVarTys actual`;`np:num`;`name:kname`;`us:klevel list`;
    `leafName:kname`;`leafLevels:klevel list`;`MAP source_eraseFVarTys params`]SOURCE_K53_SPECIALIZED_INDICES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_MAP;SOURCE_ERASE_APP_HEAD;SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;
      ALL_MAP;o_DEF;SOURCE_ERASE_BVAR_BOUND];
    REWRITE_TAC[SOURCE_ERASE_APP_ARGS]]);;
let source_k53_opened_indices_theorems=["SOURCE_K53_OPENED_RESULT_SHAPE",SOURCE_K53_OPENED_RESULT_SHAPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE K53 OPENED INDICES VERIFIED] %s\n%!" name)source_k53_opened_indices_theorems;;
