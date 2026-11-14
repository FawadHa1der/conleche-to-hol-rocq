(* Accepted own and outside class arguments stay within the original
   parameter prefix. Normal-form collection preserves that exact bound. *)
open Con_leche;;
open Source_block_seed_run;;
open Source_class_parameter_bounds;;
open Source_block_parameter_frames;;
let SOURCE_BLOCK_PASS_CLASS_BOUNDS = prove
 (`!r fe p isRec q. source_checkBlockPass r fe p isRec=INR q ==>
   ALL(\m. ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_bs_nP(source_passShape q))
     (source_majorArgs m))(source_passClasses q)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_CTOR_RUN) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `env1:kenv` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ALL(\cv. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0)(source_passFormers q)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`source_flattenEnv fe`;`p:source_block_shape`;`isRec:bool`;`env1:kenv`;
      `source_passFormers q`;`source_passShape q`]SOURCE_CHECKED_FORMERS_DECL_SCOPE) THEN
    ASM_REWRITE_TAC[GSYM ALL_MEM;SOURCE_CLOSED_WITH_PARAMS] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `holes:kexpr list`
    (X_CHOOSE_THEN `before:source_nest_state`(X_CHOOSE_THEN `after:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  MATCH_MP_TAC SOURCE_BLOCK_CLASSES_ARGS_BOUNDS THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`env1:kenv`;`source_ctxParams ctx`;`source_passCtors q`;`source_passReading q`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_BLOCK_NEST_PARAMETER_BOUNDS THEN
  MAP_EVERY EXISTS_TAC[`source_passFormers q`;`Env_find env1`;`holes:kexpr list`] THEN ASM_REWRITE_TAC[]);;
let source_pass_class_bounds_theorems=["SOURCE_BLOCK_PASS_CLASS_BOUNDS",SOURCE_BLOCK_PASS_CLASS_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PASS CLASS BOUNDS VERIFIED] %s\n%!" name)source_pass_class_bounds_theorems;;
