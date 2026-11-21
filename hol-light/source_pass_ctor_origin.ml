(* The accepted constructor checks supply global name uniqueness and
   freshness; the actual class reader retains the same complete records. *)
open Con_leche;;
open Source_class_ctor_origins;;
open Source_accepted_ctor_identity;;
open Source_former_eta_fresh;;
open Source_ctor_checked_signatures;;
let SOURCE_BLOCK_PASS_CTOR_ORIGIN_UNIQUE = prove
 (`!r fe p isRec q.
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_checkBlockPass r fe p isRec=INR q ==>
   source_keyFunctional(\ca. cv_name(FST ca))(source_flat(source_passCtors q)) /\
   ALL(\ca. Env_find(source_flattenEnv(source_passEnv q))(cv_name(FST ca))=NONE)
     (source_flat(source_passCtors q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_CTOR_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `env:kenv` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_allCtors(source_passShape q)=source_allCtors p /\
    source_passCtors q=MAP source_ms_ctors(source_bs_members(source_passShape q))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN;SOURCE_BLOCK_SORT_CTORS;SOURCE_ACCEPTED_CTOR_ROWS_EXACT];ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[GSYM SOURCE_BLOCK_ALL_CTORS] THEN
    MATCH_MP_TAC SOURCE_KEY_FUNCTIONAL_NODUP THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_FLAT_ALL] THEN
    MP_TAC(SPECL[`source_zip(source_bs_members(source_passShape q))(source_passFormers q)`;
      `r:source_calls`;`env:kenv`;`env:kenv`;`source_passShape q`;
      `(source_passCtors q,source_passSorts q)`]SOURCE_BLOCK_CTORS_FRESH) THEN
    ASM_REWRITE_TAC[FST]]);;
let SOURCE_BLOCK_PASS_CLASS_CTOR_ORIGINS = prove
 (`!r fe p isRec q tys ms.
   source_checkBlockPass r fe p isRec=INR q /\
   source_classesNfs r(source_flattenEnv(source_passEnv q))(source_passShape q)tys
     (source_passTable q)(source_passClasses q)=INR ms ==>
   ALL(\m. ALL(source_ctorOrigin(source_flattenEnv(source_passEnv q))(source_passCtors q))
     (source_majorCtors m))ms`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_CLASSES_NFS_CTOR_ORIGINS THEN
  MAP_EVERY EXISTS_TAC[`source_passClasses q`;`r:source_calls`;
    `source_passShape q`;`tys:kexpr list`;`source_passTable q`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_BLOCK_CLASSES_CTOR_ORIGINS THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`source_passShape q`;`source_ctxParams ctx`;`source_passReading q`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_BLOCK_PASS_NF_CALLER_SELECTED_IDENTITY = prove
 (`!r fe p isRec q tys ms ctx rootHoles prog hi us ds names holes cv nf c ca.
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_checkBlockPass r fe p isRec=INR q /\
   source_classesNfs r(source_flattenEnv(source_passEnv q))(source_passShape q)tys
     (source_passTable q)(source_passClasses q)=INR ms /\
   source_blockNestCtx(source_passShape q)(source_passFormers q)
     (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,rootHoles) /\
   source_nfCaller ctx(source_passCtors q)rootHoles prog hi us ds names holes cv nf /\
   MEM ca(source_majorCtors(source_getDefault ms c source_defaultMajor)) /\
   cv_name cv=cv_name(FST ca) ==> (cv,nf)=ca`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxFind ctx=Env_find(source_flattenEnv(source_passEnv q))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN;SOURCE_CTXFIND];ALL_TAC] THEN
  SUBGOAL_THEN `source_ctorOrigin(source_flattenEnv(source_passEnv q))(source_passCtors q)ca` ASSUME_TAC THENL
   [SUBGOAL_THEN `ALL(\m. ALL(source_ctorOrigin(source_flattenEnv(source_passEnv q))(source_passCtors q))
      (source_majorCtors m))ms` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_BLOCK_PASS_CLASS_CTOR_ORIGINS THEN
      MAP_EVERY EXISTS_TAC[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`tys:kexpr list`] THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL[`ms:source_target_major list`;`source_flattenEnv(source_passEnv q)`;`source_passCtors q`]
       SOURCE_DEFAULT_CLASS_CTOR_ORIGINS) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `c:num`) THEN ASM_MESON_TAC[ALL_MEM]];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_CTOR_ORIGIN_UNIQUE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_NF_CALLER_SELECTED_IDENTITY THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`source_flattenEnv(source_passEnv q)`;`source_passCtors q`;
    `rootHoles:kexpr list`;`prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;
    `names:kname list`;`holes:kexpr list`] THEN ASM_REWRITE_TAC[]);;
let source_pass_ctor_origin_theorems=[
 "SOURCE_BLOCK_PASS_CTOR_ORIGIN_UNIQUE",SOURCE_BLOCK_PASS_CTOR_ORIGIN_UNIQUE;
 "SOURCE_BLOCK_PASS_CLASS_CTOR_ORIGINS",SOURCE_BLOCK_PASS_CLASS_CTOR_ORIGINS;
 "SOURCE_BLOCK_PASS_NF_CALLER_SELECTED_IDENTITY",SOURCE_BLOCK_PASS_NF_CALLER_SELECTED_IDENTITY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PASS CTOR ORIGIN VERIFIED] %s\n%!" name)source_pass_ctor_origin_theorems;;
