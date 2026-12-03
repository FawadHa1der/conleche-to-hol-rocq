(* Moving generated field variables preserves the executed K.53 tests.
   Parameter comparison is retained because its own successful guard fixes
   every parameter below the moved range. *)
open Con_leche;;
open Source_k53_erasure_execution;;
open Source_target_k53_run;;
open Source_target_parameter_bounds;;
open Source_target_comparison_erasure;;
open Source_erased_strip;;
open Source_renamed_leaf;;
open Source_free_renaming;;
open Source_class_fields;;
open Source_nest_syntax;;
open Source_k53_leaf_arity;;
open Source_rule_split;;
open Source_target_params;;
open Source_shift_bulk;;
open Source_return_names;;
open Source_canonical_return_names;;
let SOURCE_RENAMED_NAMED_OCC = prove
 (`!e f names. source_nestOcc names 0 0(source_renameFree f e) <=> source_nestOcc names 0 0 e`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_RENAME_FREE_CLAUSES;SOURCE_NEST_OCC;LT] THEN MESON_TAC[]);;
let SOURCE_TARGET_K53_RENAMED_RUN = prove
 (`!r env p tys mc tele major field a b.
   source_targetK53 r env p tys mc tele major field=INR T /\ LENGTH(source_majorOpeners mc)<=a ==>
   source_targetK53 r env p tys mc(MAP(source_renameFree(source_moveIndex a b))tele)
    (source_renameFree(source_moveIndex a b)major)(source_renameFree(source_moveIndex a b)field)=INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`mc:source_target_major`;
   `tele:kexpr list`;`major:kexpr`;`field:kexpr`]SOURCE_TARGET_K53_RUN) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ds:kexpr list`(X_CHOOSE_THEN `leaf:kexpr`
   (X_CHOOSE_THEN `n:kname`(X_CHOOSE_THEN `usW:klevel list`(X_CHOOSE_THEN `us:klevel list` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPECL[`LENGTH(tele:kexpr list)`;`field:kexpr`;`ds:kexpr list`;`leaf:kexpr`;`source_moveIndex a b`]
   SOURCE_RENAME_FREE_STRIP) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `MAP(source_renameFree(source_moveIndex a b))ds=MAP(source_renameFree(source_moveIndex a b))tele` ASSUME_TAC THENL
   [MP_TAC(AP_TERM `MAP(source_renameFree(source_moveIndex a b))`
     (ASSUME `MAP source_eraseFVarTys ds=MAP source_eraseFVarTys tele`)) THEN
    REWRITE_TAC[GSYM MAP_o;o_DEF;SOURCE_RENAME_FREE_ERASE;ETA_AX];ALL_TAC] THEN
  SUBGOAL_THEN `MAP(source_renameFree(source_moveIndex a b))(source_drop(source_majorNumParams mc)(getAppArgs leaf))=
   MAP(source_renameFree(source_moveIndex a b))(source_drop(source_majorNumParams mc)(getAppArgs major))` ASSUME_TAC THENL
   [MP_TAC(AP_TERM `MAP(source_renameFree(source_moveIndex a b))`
     (ASSUME `MAP source_eraseFVarTys(source_drop(source_majorNumParams mc)(getAppArgs leaf))=
       MAP source_eraseFVarTys(source_drop(source_majorNumParams mc)(getAppArgs major))`)) THEN
    REWRITE_TAC[GSYM MAP_o;o_DEF;SOURCE_RENAME_FREE_ERASE;ETA_AX];ALL_TAC] THEN
  SUBGOAL_THEN `MAP(source_renameFree(source_moveIndex a b))(source_take(source_majorNumParams mc)(getAppArgs leaf))=
   MAP source_eraseFVarTys(source_take(source_majorNumParams mc)(getAppArgs leaf))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_TARGET_CLASS_PARAMETERS_RENAMED THEN MAP_EVERY EXISTS_TAC
     [`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`source_majorOpeners mc`;
      `source_majorLevels mc`;`source_majorArgs mc`;`usW:klevel list`] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_targetClassMatch r env p tys(source_majorOpeners mc)(source_majorLevels mc)(source_majorArgs mc)usW
   (MAP source_eraseFVarTys(source_take(source_majorNumParams mc)(getAppArgs leaf)))=INR T` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`source_majorOpeners mc`;
     `source_majorLevels mc`;`source_majorArgs mc`;`usW:klevel list`;
     `source_take(source_majorNumParams mc)(getAppArgs leaf)`;
     `MAP source_eraseFVarTys(source_take(source_majorNumParams mc)(getAppArgs leaf))`]SOURCE_TARGET_CLASS_ERASED_RIGHT) THEN
    ANTS_TAC THENL [REWRITE_TAC[GSYM MAP_o;o_DEF;SOURCE_ERASE_IDEMPOTENT;ETA_AX];ASM_REWRITE_TAC[] THEN MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestOcc(source_memberNames p)0 0(mkAppN(EConst n usW)
    (MAP(source_renameFree(source_moveIndex a b))(source_take(source_majorNumParams mc)(getAppArgs leaf))))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`mkAppN(EConst n usW)(source_take(source_majorNumParams mc)(getAppArgs leaf))`;
     `source_moveIndex a b`;`source_memberNames p`]SOURCE_RENAMED_NAMED_OCC) THEN
    REWRITE_TAC[SOURCE_RENAME_FREE_APP;SOURCE_RENAME_FREE_CLAUSES] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASSUME_TAC(REWRITE_RULE[ASSUME
   `MAP(source_renameFree(source_moveIndex a b))(source_take(source_majorNumParams mc)(getAppArgs leaf))=
    MAP source_eraseFVarTys(source_take(source_majorNumParams mc)(getAppArgs leaf))`]
   (ASSUME `source_nestOcc(source_memberNames p)0 0(mkAppN(EConst n usW)
    (MAP(source_renameFree(source_moveIndex a b))(source_take(source_majorNumParams mc)(getAppArgs leaf))))`)) THEN
  ASM_REWRITE_TAC[SOURCE_TARGET_K53;LENGTH_MAP;SOURCE_RENAME_FREE_HEAD;SOURCE_RENAME_FREE_CLAUSES;
   SOURCE_RENAME_FREE_ARGS;SOURCE_TAKE_MAP;SOURCE_DROP_MAP;GSYM MAP_o;o_DEF;SOURCE_RENAME_FREE_ERASE;ETA_AX]);;
let source_k53_rename_execution_theorems=[
 "SOURCE_RENAMED_NAMED_OCC",SOURCE_RENAMED_NAMED_OCC;
 "SOURCE_TARGET_K53_RENAMED_RUN",SOURCE_TARGET_K53_RENAMED_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE K53 RENAME EXECUTION VERIFIED] %s\n%!" name)source_k53_rename_execution_theorems;;
