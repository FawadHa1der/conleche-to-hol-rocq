(* The actual accepted block pass, including later class seeds, produces
   a wholly resolved normalized table in its original checking world. *)
open Con_leche;;
open Source_nf_resolved_root;;
open Source_nf_resolved_record;;
open Source_block_context_resolution;;
open Source_pass_former_resolution;;
open Source_class_argument_resolution;;
open Source_class_seed_resolution;;
open Source_resolution_block_store;;
open Source_pass_parameter_bindings;;
open Source_block_seed_run;;
open Source_block_pass_positivity;;
open Source_block_crest;;
open Source_block_bindings;;
open Source_block_telescope;;
open Source_nest_records;;
open Source_nest_root;;
open Source_record_property;;
open Source_knot;;
let SOURCE_BLOCK_POSITIVITY_NFS_RESOLVED = prove
 (`!r env find p cvs css kinds normals st ctx holes.
   source_resolutionCalls env env r /\ source_storedResolved env env /\
   source_ctxFind ctx=Env_find env /\ ALL(source_resolved env)(source_ctxNames ctx) /\
   ALL(source_constsResolve env)(APPEND(source_ctxParams ctx)holes) /\
   ALL(ALL(\ca. source_constsResolve env(cv_type(FST ca))))css /\
   source_checkBlockPositivity r env find p cvs css=INR(kinds,(normals,st)) /\
   source_blockNestCtx p cvs find=INR(ctx,holes) ==>
   source_nfAll(source_nfResolved env)st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`find:kname->constant_info option`;`p:source_block_shape`;
   `cvs:constant_val list`;`css:((constant_val#num)list)list`;`kinds:((source_nest_kind list)list)list`;
   `normals:(kexpr list)list`;`st:source_nest_state`]SOURCE_BLOCK_POSITIVITY_RUN) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx':source_nest_ctx`(X_CHOOSE_THEN `holes':kexpr list`
   (X_CHOOSE_THEN `outs:((source_nest_kind list#kexpr)list)list` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `ctx':source_nest_ctx=ctx /\ holes':kexpr list=holes` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[injectivity "sum";PAIR_EQ];ALL_TAC] THEN
  MP_TAC(SPECL[`css:((constant_val#num)list)list`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
   `holes:kexpr list`;`source_emptyNestState`;`(outs:((source_nest_kind list#kexpr)list)list,st:source_nest_state)`]
   SOURCE_NEST_ROOT_NFS_RESOLVED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SOURCE_NF_ALL_EMPTY] THEN ASM_MESON_TAC[ALL_APPEND];REWRITE_TAC[SND]]);;
let SOURCE_BLOCK_PASS_NFS_RESOLVED = prove
 (`!mode fe p isRec q.
   source_storedResolved(source_flattenEnv fe)(source_flattenEnv fe) /\
   source_projectionNames(source_flattenEnv(source_passEnv q)) /\
   source_resolutionCalls(source_flattenEnv(source_passEnv q))(source_flattenEnv(source_passEnv q))(source_core mode) /\
   source_checkBlockPass(source_core mode)fe p isRec=INR q ==>
   ALL(source_nfResolved(source_flattenEnv(source_passEnv q)))(source_passTable q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
   SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `holes:kexpr list`
   (X_CHOOSE_THEN `before:source_nest_state`(X_CHOOSE_THEN `after:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_storedResolved(source_flattenEnv(source_passEnv q))(source_flattenEnv(source_passEnv q))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_PASS_STORED_RESOLVED THEN MAP_EVERY EXISTS_TAC
     [`source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\cv. source_constsResolve(source_flattenEnv(source_passEnv q))(cv_type cv))(source_passFormers q)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_PASS_FORMER_RESOLVED THEN MAP_EVERY EXISTS_TAC
     [`source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxFind ctx=Env_find(source_flattenEnv(source_passEnv q)) /\
   ALL(source_resolved(source_flattenEnv(source_passEnv q)))(source_ctxNames ctx) /\
   ALL(source_constsResolve(source_flattenEnv(source_passEnv q)))(APPEND(source_ctxParams ctx)holes)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_NEST_SELF_RESOLVED THEN MAP_EVERY EXISTS_TAC
     [`source_passShape q`;`source_passFormers q`] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `ALL(ALL(\ca. source_constsResolve(source_flattenEnv(source_passEnv q))(cv_type(FST ca))))(source_passCtors q)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_PASS_CTOR_RESOLVED THEN MAP_EVERY EXISTS_TAC
     [`source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_nfAll(source_nfResolved(source_flattenEnv(source_passEnv q)))before` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_POSITIVITY_NFS_RESOLVED THEN MAP_EVERY EXISTS_TAC
     [`source_core mode`;`Env_find(source_flattenEnv(source_passEnv q))`;`source_passShape q`;`source_passFormers q`;
      `source_passCtors q`;`source_passKinds q`;`source_passNormals q`;`ctx:source_nest_ctx`;`holes:kexpr list`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_boundVariables(source_ctxParams ctx)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
     SOURCE_PASS_PARAMETER_BINDINGS) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_bs_nP(source_passShape q)=LENGTH(source_ctxParams ctx)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_blockNestCtx(source_passShape q)(source_passFormers q)
       (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,holes)`) THEN
    REWRITE_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[SOURCE_CTXPARAMS] THEN ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH;PAIR];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\m. ALL(source_constsResolve(source_flattenEnv(source_passEnv q)))(source_majorArgs m))(source_passClasses q)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_CLASS_ARGS_RESOLVED THEN MAP_EVERY EXISTS_TAC
     [`mode:source_mode`;`source_ctxParams ctx`;`source_passShape q`;`source_passCtors q`;`source_passReading q`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[ALL_APPEND];ALL_TAC] THEN
  SUBGOAL_THEN `source_nfAll(source_nfResolved(source_flattenEnv(source_passEnv q)))after` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_SEEDS_NFS_RESOLVED THEN MAP_EVERY EXISTS_TAC
     [`source_classSeeds ctx holes(source_passClasses q)`;`source_core mode`;`ctx:source_nest_ctx`;`before:source_nest_state`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_MESON_TAC[ALL_APPEND];MATCH_MP_TAC SOURCE_CLASS_SEEDS_RESOLVED THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `source_nfAll(source_nfResolved(source_flattenEnv(source_passEnv q)))after` THEN
  REWRITE_TAC[SOURCE_NF_ALL]);;
let source_nf_resolved_pass_theorems=[
 "SOURCE_BLOCK_POSITIVITY_NFS_RESOLVED",SOURCE_BLOCK_POSITIVITY_NFS_RESOLVED;
 "SOURCE_BLOCK_PASS_NFS_RESOLVED",SOURCE_BLOCK_PASS_NFS_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NF RESOLVED PASS VERIFIED] %s\n%!" name)source_nf_resolved_pass_theorems;;
