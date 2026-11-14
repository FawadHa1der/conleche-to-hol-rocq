(* The executed uniformity guard, full constructor validation and old table
   invariants jointly recover prior raw support of the actual canonical
   constructor.  No nonrecursive-field restriction is used. *)
open Con_leche;;
open Source_canonical_dependency_support;;
open Source_literal_prior;;
let SOURCE_UNIFORM_CANON_PRIOR = prove
 (`!env out names us np ty crest. source_constsResolve out ty /\ source_fvarRange ty=0 /\
   source_externalDependencies env ty /\ source_nestCanonCrest names us np ty=SOME crest /\
   ~source_nestOcc names 0 0 crest /\
   (!n. ~MEM n names /\ source_resolved out n ==> source_resolved env n) ==> source_constsResolve env crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_UNIFORM_SUPPORT_PULLBACK THEN
  MAP_EVERY EXISTS_TAC[`out:kenv`;`names:kname list`] THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CANON_CREST_RESOLVES];
    ASM_MESON_TAC[SOURCE_CANON_CREST_ANNOTATION_SUPPORT];
    ASM_MESON_TAC[SOURCE_CANON_CREST_EXTERNAL_SUPPORT]]);;
let SOURCE_CHECKED_UNIFORM_CANON_PRIOR = prove
 (`!mode env p isRec out cvs p1 ctx cv crest.
   source_projectionNames env /\ source_storedResolved env env /\
   source_checkBlockInds(source_core mode)env p isRec=INR(out,cvs,p1) /\
   source_ctxNames ctx=source_memberNames p1 /\
   source_checkConstantVal(source_core mode)out cv=INR T /\ source_nestUniformOk ctx cv /\
   source_nestRootCanon ctx cv=SOME crest ==> source_constsResolve env crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~source_nestOcc(source_ctxNames ctx)0 0 crest` ASSUME_TAC THENL
   [UNDISCH_TAC `source_nestUniformOk ctx cv` THEN ASM_REWRITE_TAC[SOURCE_NEST_UNIFORM_OK] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_constsResolve out(cv_type cv) /\ source_fvarRange(cv_type cv)=0` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN;SOURCE_HAS_FVAR];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_UNIFORM_CANON_PRIOR THEN
  MAP_EVERY EXISTS_TAC[`out:kenv`;`source_ctxNames ctx`;`MAP LParam(source_ctxLps ctx)`;`source_ctxNumParams ctx`;
    `source_instantiateLevels(cv_lparams cv)(MAP LParam(source_ctxLps ctx))(cv_type cv)`] THEN
  ASM_REWRITE_TAC[SOURCE_RESOLVE_LEVELS;SOURCE_LEVELS_RANGE;SOURCE_EXTERNAL_LEVELS_SUPPORT] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_EXTERNAL_DEPENDENCIES] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_CHECKED_FORMER_PROJECTION_SUPPORT];
      MATCH_MP_TAC SOURCE_LITERAL_EXTERNAL_SUPPORT THEN
      MATCH_MP_TAC SOURCE_CHECKED_FORMER_LITERAL_PRIOR THEN
      MAP_EVERY EXISTS_TAC[`mode:source_mode`;`source_core mode`;`p:source_block_shape`;`isRec:bool`;
        `out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`] THEN ASM_REWRITE_TAC[]];
    ASM_MESON_TAC[SOURCE_NEST_ROOT_CANON];
    REWRITE_TAC[SOURCE_RESOLVED] THEN ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_OUTSIDE]]);;
let SOURCE_CHECKED_UNIFORM_CREST_PRIOR = prove
 (`!mode env p isRec out cvs p1 ctx holes cv crest.
   source_projectionNames env /\ source_storedResolved env env /\
   source_checkBlockInds(source_core mode)env p isRec=INR(out,cvs,p1) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,holes) /\
   source_checkConstantVal(source_core mode)out cv=INR T /\ source_nestUniformOk ctx cv /\
   source_nestCrest(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)holes
     (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_ctxLps ctx))(cv_type cv))=SOME crest ==>
   source_constsResolve env crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxNames ctx=source_memberNames p1 /\ LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[Source_accepted_root_records.SOURCE_BLOCK_CONTEXT_GEOMETRY];ALL_TAC] THEN
  UNDISCH_TAC `source_nestCrest(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)holes
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_ctxLps ctx))(cv_type cv))=SOME crest` THEN
  REWRITE_TAC[SOURCE_NEST_CREST;SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `canon:kexpr` STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_REPLACE_FVARS_RESOLVES THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_KEY_MAP_RESOLVES;SOURCE_ACCEPTED_BLOCK_CONTEXT_RESOLVES];
    MATCH_MP_TAC SOURCE_CHECKED_UNIFORM_CANON_PRIOR THEN
    MAP_EVERY EXISTS_TAC[`mode:source_mode`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;
      `p1:source_block_shape`;`ctx:source_nest_ctx`;`cv:constant_val`] THEN
    ASM_REWRITE_TAC[SOURCE_NEST_ROOT_CANON] THEN ASM_MESON_TAC[]]);;
let source_uniform_crest_support_theorems=[
 "SOURCE_UNIFORM_CANON_PRIOR",SOURCE_UNIFORM_CANON_PRIOR;
 "SOURCE_CHECKED_UNIFORM_CANON_PRIOR",SOURCE_CHECKED_UNIFORM_CANON_PRIOR;
 "SOURCE_CHECKED_UNIFORM_CREST_PRIOR",SOURCE_CHECKED_UNIFORM_CREST_PRIOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE UNIFORM CREST SUPPORT VERIFIED] %s\n%!" name)source_uniform_crest_support_theorems;;
