(* Uniform block entry, root/seed walks, and post-normalization sort checks. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
open Source_inference;;
open Source_declaration_checks;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_block_constructors;;
open Source_nest_records;;
open Source_nest_syntax;;
open Source_nest_context;;
open Source_nest_fields;;
open Source_nest_frames;;
open Source_nest_walk;;
let SOURCE_NEST_ROOT_CANON = new_definition
 `source_nestRootCanon ctx cv=source_nestCanonCrest(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxNumParams ctx)
   (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_ctxLps ctx))(cv_type cv))`;;
let SOURCE_PI_DOMS_OCC = new_recursive_definition num_RECURSION
 `(!names lo hi e. source_piDomsOcc names lo hi 0 e <=> F) /\
  (!n names lo hi e. source_piDomsOcc names lo hi(SUC n)e <=> match e with
    EForall a b -> source_nestOcc names lo hi a \/ source_piDomsOcc names lo hi n b | _ -> F)`;;
let SOURCE_NEST_UNIFORM_OK = new_definition
 `source_nestUniformOk ctx cv <=>
   ~source_piDomsOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx 0)(source_ctxNumParams ctx)(cv_type cv) /\
   (match source_nestRootCanon ctx cv with SOME crest -> ~source_nestOcc(source_ctxNames ctx)0 0 crest | NONE -> F)`;;
let SOURCE_NEST_UNIFORM = new_definition
 `source_nestUniform ctx(css:((constant_val#num)list)list)=
   source_guard(ALL(ALL(\c. source_nestUniformOk ctx(FST c)))css)SourceInvalid SourceUniformOccurrence`;;
let SOURCE_NEST_ROOT = new_recursive_definition list_RECURSION
 `(!r env ctx holes st. source_nestRoot r env ctx holes [] st=INR([],st)) /\
  (!cs css r env ctx holes st. source_nestRoot r env ctx holes(CONS cs css)st=
   source_bind(source_nestCtors ctx r env(\crest. source_nestPos r env ctx(source_whnfWalkFuel crest))[]
     (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes cs st)(\q.
   source_bind(source_nestRoot r env ctx holes css(SND q))(\qs. INR(CONS(FST q)(FST qs),SND qs))))`;;
let SOURCE_NEST_SEED_OF = new_definition
 `source_nestSeedOf ctx holes i us ds(np:num)=
   (SourceNestKey i us(MAP(\x. source_replaceFVars(source_nestKeyMap(source_ctxParams ctx)holes)
     (source_replaceApps(source_nestCanonSub(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxNumParams ctx))0(source_ctxNumParams ctx)x))ds),np)`;;
let SOURCE_SEED_FUEL_GO = new_recursive_definition list_RECURSION
 `(!acc. source_seedFuelGo acc []=acc) /\
  (!d ds acc. source_seedFuelGo acc(CONS d ds)=source_seedFuelGo(MAX acc(source_whnfWalkFuel d))ds)`;;
let SOURCE_NEST_SEEDS = new_recursive_definition list_RECURSION
 `(!r env ctx st. source_nestSeeds r env ctx [] st=INR st) /\
  (!seed seeds r env ctx st. source_nestSeeds r env ctx(CONS seed seeds)st=
   let key=FST seed in let np=SND seed in
   let fuel=source_seedFuelGo 1024(source_keyArgs key) in
   source_bind(source_nestInstType ctx(source_hiAt ctx 0)key)(\q.
   source_bind(source_nestContKey ctx r env(source_nestPos r env ctx fuel)[]0(source_keyName key)(source_keyLevels key)(source_keyArgs key)np(SND q)st)(\res.
    source_nestSeeds r env ctx seeds(SND res))))`;;
let SOURCE_NESTED_BLOCK_POSITIVITY = new_definition
 `source_nestedBlockPositivity r env ctx css=
   source_bind(source_unwrap SourceInternal SourceMissingHole(source_nestHoles ctx))(\holes.
   source_bind(source_nestUniform ctx css)(\unused.
   source_bind(source_nestRoot r env ctx holes css source_emptyNestState)(\q.
    INR(SourceNestedPositivity(source_stateKeys(SND q))(MAP(MAP FST)(FST q))
       (MAP(MAP SND)(FST q))(source_stateCtorNfs(SND q))))))`;;
let SOURCE_CHECK_ABS_CTOR_SORTS = new_recursive_definition list_RECURSION
 `(!r env ctx outs. source_checkAbsCtorSorts r env ctx [] outs=INR T) /\
  (!c cs r env ctx outs. source_checkAbsCtorSorts r env ctx(CONS(c:constant_val#num)cs)outs=
   match outs with [] -> INR T | CONS(item:source_nest_kind list#kexpr)os ->
   source_bind(source_guard(source_exprParams(source_ctxLps ctx)(SND item))SourceInternal SourceUndeclaredLevel)(\unused.
   source_bind(source_unwrap SourceInternal SourceCtorTelescope(source_openPisAtFvars(SND c)(SND item)(source_hiAt ctx 0)))(\xq.
   source_bind(source_checkStructFieldSortsI r env(uc_equiv(source_ctxSort ctx)LZero=SOME T)F(source_ctxSort ctx)(source_hiAt ctx 0)(FST xq)[](SND c))(\unused.
    source_checkAbsCtorSorts r env ctx cs os))))`;;
let SOURCE_CHECK_ABS_CTOR_SORTS_ALL = new_recursive_definition list_RECURSION
 `(!r env ctx oss. source_checkAbsCtorSortsAll r env ctx [] oss=INR T) /\
  (!cs css r env ctx oss. source_checkAbsCtorSortsAll r env ctx(CONS cs css)oss=match oss with [] -> INR T | CONS os rest ->
   source_bind(source_checkAbsCtorSorts r env ctx cs os)(\unused. source_checkAbsCtorSortsAll r env ctx css rest))`;;
let SOURCE_CHECK_BLOCK_POSITIVITY = new_definition
 `source_checkBlockPositivity r env find p cvs css=
   source_bind(source_blockNestCtx p cvs find)(\q.
   source_bind(source_nestUniform(FST q)css)(\unused.
   source_bind(source_nestRoot r env(FST q)(SND q)css source_emptyNestState)(\res.
   source_bind(source_checkAbsCtorSortsAll r env(FST q)css(FST res))(\unused.
    INR(MAP(MAP FST)(FST res),(MAP(MAP SND)(FST res),SND res))))))`;;
let SOURCE_BLOCK_NESTED_BIT = new_definition
 `source_blockNestedBit p kinds <=> ~source_nestKindsFlat kinds \/
   EX(\rc. ~(source_rs_tgt rc<source_blockK p))(source_bs_recs p)`;;
let SOURCE_NEST_UNIFORM_RUN = prove
 (`!ctx css. source_nestUniform ctx css=INR T <=> ALL(ALL(\c. source_nestUniformOk ctx(FST c)))css`,
  REWRITE_TAC[SOURCE_NEST_UNIFORM;SOURCE_GUARD_RUN]);;
let SOURCE_NEST_ROOT_LENGTH = prove
 (`!css r env ctx holes st outs st'. source_nestRoot r env ctx holes css st=INR(outs,st') ==> LENGTH outs=LENGTH css`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_ROOT;injectivity "sum";PAIR_EQ] THEN MESON_TAC[LENGTH];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_ROOT;SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:(source_nest_kind list#kexpr)list#source_nest_state`
     (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `qs:((source_nest_kind list#kexpr)list)list#source_nest_state` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `LENGTH(FST(qs:((source_nest_kind list#kexpr)list)list#source_nest_state))=LENGTH(t:((constant_val#num)list)list)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PAIR]; ASM_MESON_TAC[LENGTH]]]);;
let SOURCE_BLOCK_POSITIVITY_RUN = prove
 (`!r env find p cvs css kinds normals st.
   source_checkBlockPositivity r env find p cvs css=INR(kinds,(normals,st)) ==>
   ?ctx holes outs. source_blockNestCtx p cvs find=INR(ctx,holes) /\
    ALL(ALL(\c. source_nestUniformOk ctx(FST c)))css /\
    source_nestRoot r env ctx holes css source_emptyNestState=INR(outs,st) /\
    source_checkAbsCtorSortsAll r env ctx css outs=INR T /\
    kinds=MAP(MAP FST)outs /\ normals=MAP(MAP SND)outs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_POSITIVITY;SOURCE_BIND_SUCCESS;EXISTS_PAIR_THM;FST;SND;injectivity "sum";PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!css r env ctx oss x. source_checkAbsCtorSortsAll r env ctx css oss=INR x ==> x=T` ASSUME_TAC THENL
   [LIST_INDUCT_TAC THENL
     [REWRITE_TAC[SOURCE_CHECK_ABS_CTOR_SORTS_ALL;injectivity "sum"] THEN MESON_TAC[];
      REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_ABS_CTOR_SORTS_ALL] THEN
      STRUCT_CASES_TAC(ISPEC `oss:((source_nest_kind list#kexpr)list)list`(cases "list")) THEN
      REWRITE_TAC[SOURCE_BIND_SUCCESS;injectivity "sum"] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]];
    MAP_EVERY EXISTS_TAC [`p1:source_nest_ctx`;`p2:kexpr list`;`p1':((source_nest_kind list#kexpr)list)list`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[SOURCE_NEST_UNIFORM;SOURCE_GUARD_RUN]); ASM_MESON_TAC[]]]);;
let source_nest_root_theorems = [
 "SOURCE_NEST_UNIFORM_RUN",SOURCE_NEST_UNIFORM_RUN;
 "SOURCE_NEST_ROOT_LENGTH",SOURCE_NEST_ROOT_LENGTH;
 "SOURCE_BLOCK_POSITIVITY_RUN",SOURCE_BLOCK_POSITIVITY_RUN];;
let ()=List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NEST ROOT VERIFIED] %s\n%!" name)source_nest_root_theorems;;
