(* Recursive calls reapply every common argument in its actual generated
   order. Annotated source parameters and synthetic slots both read the
   supplied prefix, even below constructor fields and local call binders. *)
open Con_leche;;
open Source_bound_variables;;
open Source_generated_arguments;;
let SOURCE_RULE_PREFIX_VARS = new_definition
 `source_rulePrefixVars g=MAP(\i. if i<source_genNumParams g then source_getDefault(source_genParams g)i(EBVar 0)
    else source_slotVar g(i-source_genNumParams g))(list_of_seq(\i. i)(LENGTH(source_genPrefix g)))`;;
let SOURCE_RULE_PREFIX_VARIABLE = prove
 (`!g i. source_boundVariables(source_genParams g) /\ LENGTH(source_genParams g)=source_genNumParams g /\
   i<LENGTH(source_genPrefix g) ==> ?ty. EL i(source_rulePrefixVars g)=EFVar i ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_RULE_PREFIX_VARS;EL_MAP;LENGTH_LIST_OF_SEQ;EL_LIST_OF_SEQ] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `?ty. EL i(source_genParams g)=EFVar i ty` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `source_boundVariables(source_genParams g)` THEN REWRITE_TAC[SOURCE_BOUND_VARIABLES] THEN
      DISCH_THEN(MP_TAC o SPECL[`i:num`;`EL i(source_genParams g)`]) THEN
      ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN MESON_TAC[];
      EXISTS_TAC `ty:kexpr` THEN ASM_REWRITE_TAC[SOURCE_GET_DEFAULT]];
    EXISTS_TAC `ESort LZero` THEN REWRITE_TAC[SOURCE_SLOT_VAR] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_MESON_TAC[NOT_LT;SUB_ADD;ADD_SYM]]);;
let SOURCE_RULE_PREFIX_BOUNDS = prove
 (`!g. source_boundVariables(source_genParams g) /\ LENGTH(source_genParams g)=source_genNumParams g ==>
   ALL(\e. source_fvarRange e<=LENGTH(source_genPrefix g) /\ source_bvarBound e=0)(source_rulePrefixVars g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM ALL_EL;SOURCE_RULE_PREFIX_VARS;LENGTH_MAP;LENGTH_LIST_OF_SEQ] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`i:num`]SOURCE_RULE_PREFIX_VARIABLE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ty:kexpr` MP_TAC) THEN REWRITE_TAC[SOURCE_RULE_PREFIX_VARS] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_BVARBOUND;LE_SUC_LT]);;
let SOURCE_RULE_PREFIX_VALUES = prove
 (`!g S cval env phi rho prefix extra.
   source_boundVariables(source_genParams g) /\ LENGTH(source_genParams g)=source_genNumParams g /\
   LENGTH(prefix:V list)=LENGTH(source_genPrefix g) ==>
   MAP(\e. interp S cval env(source_readAt(LENGTH prefix+LENGTH extra)e)phi
     (source_consValues(APPEND prefix extra)rho))(source_rulePrefixVars g)=prefix`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LIST_EQ;LENGTH_MAP] THEN
  SUBGOAL_THEN `LENGTH(source_rulePrefixVars g)=LENGTH(prefix:V list)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_RULE_PREFIX_VARS;LENGTH_MAP;LENGTH_LIST_OF_SEQ];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[EL_MAP] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`i:num`]SOURCE_RULE_PREFIX_VARIABLE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ty:kexpr` SUBST1_TAC) THEN
  SUBGOAL_THEN `i<LENGTH(APPEND(prefix:V list)extra)` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND] THEN ASM_MESON_TAC[LTE_TRANS;LE_ADD];ALL_TAC] THEN
  MP_TAC(SPECL[`APPEND(prefix:V list)extra`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`rho:num->V`;`i:num`;`ty:kexpr`]SOURCE_READ_VARIABLE_VALUE) THEN
  ASM_SIMP_TAC[LENGTH_APPEND;EL_APPEND]);;
let source_rule_prefix_values_theorems=[
 "SOURCE_RULE_PREFIX_VARIABLE",SOURCE_RULE_PREFIX_VARIABLE;
 "SOURCE_RULE_PREFIX_BOUNDS",SOURCE_RULE_PREFIX_BOUNDS;
 "SOURCE_RULE_PREFIX_VALUES",SOURCE_RULE_PREFIX_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RULE PREFIX VALUES VERIFIED] %s\n%!" name)source_rule_prefix_values_theorems;;
