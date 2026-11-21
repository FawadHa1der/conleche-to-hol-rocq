(* The accepted outside-major guard and actual seed restoration determine
   both the scope and the exact annotations of every seed parameter. *)
open Con_leche;;
open Source_seed_argument_bindings;;
open Source_class_seed_bounds;;
open Source_block_crest;;
let SOURCE_CLASS_SEEDS_BINDINGS = prove
 (`!ctx holes ms. LENGTH(APPEND(source_ctxParams ctx)holes)=source_hiAt ctx 0 /\
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   ALL(\m. source_majorMember m=NONE ==>
     ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_ctxNumParams ctx)(source_majorArgs m))ms ==>
   ALL(\seed. ALL(\a. source_frame(source_hiAt ctx 0)a /\
    source_knownVariables(APPEND(source_ctxParams ctx)holes)a)(source_keyArgs(FST seed)))
    (source_classSeeds ctx holes ms)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM ALL_MEM] THEN REWRITE_TAC[SOURCE_CLASS_SEEDS;SOURCE_FILTER_MAP_MEMBER] THEN
  X_GEN_TAC `seed:source_nest_key#num` THEN
  DISCH_THEN(X_CHOOSE_THEN `m:source_target_major` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `source_majorMember m`(cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `i:num` ASSUME_TAC)) THEN
  FIRST_X_ASSUM(fun th->RULE_ASSUM_TAC(REWRITE_RULE[th;distinctness "option";injectivity "option"]) THEN ASSUME_TAC th) THENL
   [FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`seed:source_nest_key#num` then SUBST_ALL_TAC(SYM th) else failwith "seed output") THEN
    MATCH_MP_TAC SOURCE_NEST_SEED_ARGUMENT_BINDINGS THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM];
    ASM_MESON_TAC[]]);;
let SOURCE_BLOCK_CLASS_SEEDS_BINDINGS = prove
 (`!r env stored p cvs ctx holes ctors rd ms.
   source_envScoped stored /\ ALL(\cv. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0)cvs /\
   source_blockNestCtx p cvs(Env_find stored)=INR(ctx,holes) /\
   source_checkBlockClasses r env p(source_ctxParams ctx)ctors=INR(rd,ms) ==>
   ALL(\seed. ALL(\a. source_frame(source_hiAt ctx 0)a /\
    source_knownVariables(APPEND(source_ctxParams ctx)holes)a)(source_keyArgs(FST seed)))
    (source_classSeeds ctx holes ms)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxNumParams ctx=source_bs_nP p` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN;SOURCE_CTXNUMPARAMS];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_CLASS_SEEDS_BINDINGS THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[Source_block_crest.SOURCE_BLOCK_CONTEXT_GEOMETRY];
    MATCH_MP_TAC SOURCE_BLOCK_NEST_BINDINGS THEN
    MAP_EVERY EXISTS_TAC[`p:source_block_shape`;`cvs:constant_val list`;`Env_find stored`] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[ALL_MEM;SOURCE_SCOPE_DECLARATION;SOURCE_CLOSED_WITH_PARAMS;toConstantVal];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_BLOCK_CLASSES_OUTSIDE_BOUNDS THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`source_ctxParams ctx`;`ctors:((constant_val#num)list)list`;`rd:source_class_read`] THEN
    ASM_REWRITE_TAC[]]);;
let source_class_seed_bindings_theorems=[
 "SOURCE_CLASS_SEEDS_BINDINGS",SOURCE_CLASS_SEEDS_BINDINGS;
 "SOURCE_BLOCK_CLASS_SEEDS_BINDINGS",SOURCE_BLOCK_CLASS_SEEDS_BINDINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS SEED BINDINGS VERIFIED] %s\n%!" name)source_class_seed_bindings_theorems;;
