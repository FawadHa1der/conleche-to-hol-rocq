(* Seed restoration preserves the supported actual class parameters;
   canonical placeholders and bound-context replacement introduce no names. *)
open Con_leche;;
open Source_resolution_crest;;
open Source_class_targets;;
open Source_class_records;;
open Source_nest_root;;
open Source_nest_records;;
open Source_projection_run;;
open Source_nest_syntax;;
let SOURCE_NEST_SEED_ARGS_RESOLVED = prove
 (`!env ctx holes n us ds np.
   ALL(source_constsResolve env)(APPEND(source_ctxParams ctx)holes) /\ ALL(source_constsResolve env)ds ==>
   ALL(source_constsResolve env)(source_keyArgs(FST(source_nestSeedOf ctx holes n us ds np)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_NEST_SEED_OF;FST;SOURCE_KEYARGS;ALL_MAP;o_DEF] THEN
  UNDISCH_TAC `ALL(source_constsResolve env)(ds:kexpr list)` THEN
  MATCH_MP_TAC MONO_ALL THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC SOURCE_REPLACE_FVARS_RESOLVES THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_KEY_MAP_RESOLVES];
    MATCH_MP_TAC SOURCE_REPLACE_APPS_RESOLVES THEN CONJ_TAC THENL
     [MESON_TAC[SOURCE_CANON_SUB_RESOLVES];FIRST_ASSUM ACCEPT_TAC]]);;
let SOURCE_CLASS_SEEDS_RESOLVED = prove
 (`!env ctx holes ms.
   ALL(source_constsResolve env)(APPEND(source_ctxParams ctx)holes) /\
   ALL(\m. ALL(source_constsResolve env)(source_majorArgs m))ms ==>
   ALL(\seed. ALL(source_constsResolve env)(source_keyArgs(FST seed)))(source_classSeeds ctx holes ms)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM ALL_MEM] THEN
  REWRITE_TAC[SOURCE_CLASS_SEEDS;SOURCE_FILTER_MAP_MEMBER] THEN X_GEN_TAC `seed:source_nest_key#num` THEN
  DISCH_THEN(X_CHOOSE_THEN `m:source_target_major` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `source_majorMember m`(cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `i:num` ASSUME_TAC)) THEN
  FIRST_X_ASSUM(fun th->RULE_ASSUM_TAC(REWRITE_RULE[th;distinctness "option";injectivity "option"]) THEN ASSUME_TAC th) THENL
   [FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`seed:source_nest_key#num` then SUBST_ALL_TAC(SYM th) else failwith "seed output") THEN
    MATCH_MP_TAC SOURCE_NEST_SEED_ARGS_RESOLVED THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM];
    ASM_MESON_TAC[]]);;
let source_class_seed_resolution_theorems=[
 "SOURCE_NEST_SEED_ARGS_RESOLVED",SOURCE_NEST_SEED_ARGS_RESOLVED;
 "SOURCE_CLASS_SEEDS_RESOLVED",SOURCE_CLASS_SEEDS_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS SEED RESOLUTION VERIFIED] %s\n%!" name)source_class_seed_resolution_theorems;;
