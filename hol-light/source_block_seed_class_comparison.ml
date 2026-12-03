(* Executed seed comparison for every generated outside class, with all
   binding, annotation and parameter-bound premises recovered from the
   real block context and class-building calls. *)
open Con_leche;;
open Source_seed_class_comparison;;
open Source_block_seed_parameter_shape;;
open Source_generated_outside_seed_bounds;;
open Source_block_bindings;;
open Source_value_scope;;
open Source_constants;;
let SOURCE_BLOCK_SEED_CLASS_COMPARISON = prove
 (`!r env genEnv stored p cvs ctx holes ctors rd ms tys tbl out major.
   source_envScoped stored /\ ALL(\cv. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0)cvs /\
   source_blockNestCtx p cvs(Env_find stored)=INR(ctx,holes) /\
   source_checkBlockClasses r env p(source_ctxParams ctx)ctors=INR(rd,ms) /\
   source_classesNfs r genEnv p tys tbl ms=INR out /\ MEM major out /\ source_majorMember major=NONE ==>
   source_targetClassMatch r genEnv p tys(source_majorOpeners major)(source_majorLevels major)(source_majorArgs major)
    (source_keyLevels(FST(source_nestSeedOf ctx holes(source_majorInd major)(source_majorLevels major)
      (source_majorArgs major)(source_majorNumParams major))))
    (MAP(source_replaceFVars(source_nestHoleImg ctx[]))
     (source_keyArgs(FST(source_nestSeedOf ctx holes(source_majorInd major)(source_majorLevels major)
      (source_majorArgs major)(source_majorNumParams major)))))=INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_boundVariables(APPEND(source_ctxParams ctx)holes)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_NEST_BINDINGS THEN
    MAP_EVERY EXISTS_TAC[`p:source_block_shape`;`cvs:constant_val list`;`Env_find stored`] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[ALL_MEM;SOURCE_SCOPE_DECLARATION;SOURCE_CLOSED_WITH_PARAMS;toConstantVal];ALL_TAC] THEN
  MP_TAC(SPECL[`p:source_block_shape`;`cvs:constant_val list`;`Env_find stored`;`ctx:source_nest_ctx`;`holes:kexpr list`]
   SOURCE_BLOCK_SEED_PARAMETER_SHAPE) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`genEnv:kenv`;`p:source_block_shape`;`source_ctxParams ctx`;
    `ctors:((constant_val#num)list)list`;`rd:source_class_read`;`ms:source_target_major list`;
    `tys:kexpr list`;`tbl:source_nest_ctor_nf list`;`out:source_target_major list`;`major:source_target_major`]
   SOURCE_GENERATED_OUTSIDE_SEED_BOUNDS) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MATCH_MP_TAC SOURCE_SEED_CLASS_COMPARISON THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[ALL_MEM]);;
let source_block_seed_class_comparison_theorems=[
 "SOURCE_BLOCK_SEED_CLASS_COMPARISON",SOURCE_BLOCK_SEED_CLASS_COMPARISON];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BLOCK SEED CLASS COMPARISON VERIFIED] %s\n%!" name)source_block_seed_class_comparison_theorems;;
