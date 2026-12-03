(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_pass_class_resolution;;
open Source_anyfuel_pass_support_services;;
open Source_anyfuel_prefix;;
open Source_block_context_resolution;;
open Source_class_seed_positive;;
open Source_class_seed_resolution;;
open Source_knot;;
open Source_pass_former_resolution;;
open Source_positivity_bound_certificate;;
open Source_positivity_bound_seed_certificate;;
open Source_positivity_certified_support;;
open Source_positivity_constructor_forest_support;;
open Source_positivity_instantiated_certificate;;
open Source_positivity_prepared_forest;;
open Source_positivity_seed_forest_support;;
open Source_resolution_block_store;;

let source_anyfuel_supported_pass_forest_spec th bindings =
 ISPECL(List.map(fun v->try List.assoc(fst(dest_var v))bindings with Not_found->v)
  (fst(strip_forall(concl th))))th;;

let SOURCE_ANYFUEL_BLOCK_PASS_SUPPORTED_FOREST = prove
 (`!S cval phi native mode anyFuel. !oldCalls:source_calls. !ds pins fe p isRec pass env.
   env=source_flattenEnv(source_passEnv pass) /\
   source_anyFuelPrefix ds pins fe /\
   source_checkBlockPass(source_pureKnot mode anyFuel)fe p isRec=INR pass /\
   source_callsSound S cval env phi(source_pureKnot mode anyFuel) /\
   source_natCertified S native env /\ source_wfCertified S native env /\
   source_envScoped(source_flattenEnv fe) ==>
   ?ctx holes forests.
    source_blockNestCtx(source_passShape pass)(source_passFormers pass)(Env_find env)=INR(ctx,holes) /\
    ALL2(\cs ts. source_posInstDeriv(source_pureKnot mode anyFuel)env ctx
     (SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)
      (source_ctxNames ctx)holes cs)ts)(source_passCtors pass)forests /\
    source_posBoundCertifiedForest(source_pureKnot mode anyFuel)env ctx(source_passTable pass)
     (APPEND(source_ctxParams ctx)holes)(source_posAcceptedForest(source_pureKnot mode anyFuel)pass ctx holes forests) /\
    ALL(source_posLeafKey ctx)(source_posForest(source_posAcceptedForest(source_pureKnot mode anyFuel)pass ctx holes forests)) /\
    (!seed. MEM seed(source_classSeeds ctx holes(source_passClasses pass)) ==>
     source_posKey(source_posBoundSeedNode(source_pureKnot mode anyFuel)env ctx(source_passTable pass)
       (APPEND(source_ctxParams ctx)holes)(FST seed))=FST seed) /\
    source_ctxFind ctx=Env_find env /\ ALL(source_resolved env)(source_ctxNames ctx) /\
    ALL(source_constsResolve env)(APPEND(source_ctxParams ctx)holes) /\
    source_posForestSupport env ctx(source_posAcceptedForest(source_pureKnot mode anyFuel)pass ctx holes forests)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(source_anyfuel_supported_pass_forest_spec SOURCE_ANYFUEL_ACCEPTED_PASS_SUPPORT_METADATA
   ["r",`oldCalls:source_calls`;"cr",`source_pureKnot mode anyFuel`;"q",`pass:source_block_pass`]) THEN
  REWRITE_TAC[GSYM(ASSUME `env=source_flattenEnv(source_passEnv pass)`)] THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(source_anyfuel_supported_pass_forest_spec SOURCE_ANYFUEL_ACCEPTED_PASS_RESOLUTION_CORE
   ["r",`oldCalls:source_calls`;"cr",`source_pureKnot mode anyFuel`;"q",`pass:source_block_pass`;
    "cval",`native:kname->(kname->num)->V`]) THEN
  REWRITE_TAC[GSYM(ASSUME `env=source_flattenEnv(source_passEnv pass)`)] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(source_anyfuel_supported_pass_forest_spec SOURCE_BLOCK_PASS_PREPARED_FOREST
   ["r",`source_pureKnot mode anyFuel`;"q",`pass:source_block_pass`]) THEN
  REWRITE_TAC[GSYM(ASSUME `env=source_flattenEnv(source_passEnv pass)`)] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `holes:kexpr list`
   (X_CHOOSE_THEN `forests:(source_pos_tree list)list` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `ALL(\cv. source_constsResolve env(cv_type cv))(source_passFormers pass)` ASSUME_TAC THENL
   [MP_TAC(source_anyfuel_supported_pass_forest_spec SOURCE_BLOCK_PASS_FORMER_RESOLVED
     ["r",`source_pureKnot mode anyFuel`;"q",`pass:source_block_pass`]) THEN
    REWRITE_TAC[GSYM(ASSUME `env=source_flattenEnv(source_passEnv pass)`)] THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(SPECL[`env:kenv`;`source_passShape pass`;`source_passFormers pass`;`ctx:source_nest_ctx`;`holes:kexpr list`]
   SOURCE_BLOCK_NEST_SELF_RESOLVED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `ALL(ALL(\ca. source_constsResolve env(cv_type(FST ca))))(source_passCtors pass)` ASSUME_TAC THENL
   [MP_TAC(source_anyfuel_supported_pass_forest_spec SOURCE_BLOCK_PASS_CTOR_RESOLVED
     ["r",`source_pureKnot mode anyFuel`;"q",`pass:source_block_pass`]) THEN
    REWRITE_TAC[GSYM(ASSUME `env=source_flattenEnv(source_passEnv pass)`)] THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(source_anyfuel_supported_pass_forest_spec SOURCE_ANYFUEL_BLOCK_PASS_CLASS_ARGS_RESOLVED
   ["q",`pass:source_block_pass`]) THEN
  REWRITE_TAC[GSYM(ASSUME `env=source_flattenEnv(source_passEnv pass)`)] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`source_passCtors pass`;`source_pureKnot mode anyFuel`;`env:kenv`;`ctx:source_nest_ctx`;`holes:kexpr list`;
   `forests:(source_pos_tree list)list`]SOURCE_POS_CONSTRUCTOR_FORESTS_SUPPORT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `source_posInstCertifiedForest(source_pureKnot mode anyFuel)env ctx(source_passTable pass)
    (source_posAcceptedForest(source_pureKnot mode anyFuel)pass ctx holes forests)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_posBoundCertifiedForest(source_pureKnot mode anyFuel)env ctx(source_passTable pass)
     (APPEND(source_ctxParams ctx)holes)(source_posAcceptedForest(source_pureKnot mode anyFuel)pass ctx holes forests)`) THEN
    REWRITE_TAC[SOURCE_POS_BOUND_CERTIFIED_FOREST] THEN SIMP_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`env:kenv`;`ctx:source_nest_ctx`;`holes:kexpr list`;`source_passClasses pass`]
   SOURCE_CLASS_SEEDS_RESOLVED) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`env:kenv`;`source_passShape pass`;`source_passParams pass`;`source_passCtors pass`;
   `source_passReading pass`;`source_passClasses pass`;`ctx:source_nest_ctx`;`holes:kexpr list`]
   SOURCE_BLOCK_CLASS_SEEDS_POSITIVE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`env:kenv`;`ctx:source_nest_ctx`;`source_passTable pass`;
   `source_classSeeds ctx holes(source_passClasses pass)`;
   `\seed:source_nest_key#num. source_posBoundSeedNode(source_pureKnot mode anyFuel)env ctx(source_passTable pass)
     (APPEND(source_ctxParams ctx)holes)(FST seed)`]SOURCE_POS_SEED_FOREST_ROOT_SUPPORT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MP_TAC(ASSUME `source_posInstCertifiedForest(source_pureKnot mode anyFuel)env ctx(source_passTable pass)
      (source_posAcceptedForest(source_pureKnot mode anyFuel)pass ctx holes forests)`) THEN
    REWRITE_TAC[SOURCE_POS_ACCEPTED_FOREST;SOURCE_POS_INST_CERTIFIED_APPEND;
      GSYM(ASSUME `env=source_flattenEnv(source_passEnv pass)`)] THEN SIMP_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN `source_posForestSupport env ctx(source_posAcceptedForest(source_pureKnot mode anyFuel)pass ctx holes forests)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_CERTIFIED_FOREST_SUPPORT THEN
    MAP_EVERY EXISTS_TAC[`source_pureKnot mode anyFuel`;`source_passTable pass`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[SOURCE_POS_ACCEPTED_FOREST;GSYM(ASSUME `env=source_flattenEnv(source_passEnv pass)`);ALL_APPEND] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`holes:kexpr list`;`forests:(source_pos_tree list)list`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_anyfuel_positivity_supported_pass_forest_theorems=[
 "SOURCE_ANYFUEL_BLOCK_PASS_SUPPORTED_FOREST",SOURCE_ANYFUEL_BLOCK_PASS_SUPPORTED_FOREST];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_positivity_supported_pass_forest_theorems;;
