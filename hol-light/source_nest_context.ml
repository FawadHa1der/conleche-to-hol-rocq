(* Stored container lookup, canonical holes, and instantiated container types. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
open Source_inference;;
open Source_quick;;
open Source_canon;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_nest_records;;
open Source_nest_syntax;;
let SOURCE_GET_DEFAULT = new_definition
 `source_getDefault(xs:A list)i d=if i<LENGTH xs then EL i xs else d`;;
let SOURCE_NEST_CTOR_ENTRY = new_definition
 `source_nestCtorEntry c ci=match ci with CICtor cv np nf ->
   (match source_stripPis(np+nf)(cv_type cv) with SOME(ds,body) ->
     (match getAppFn body with EConst n us -> if n=c then SOME(cv,(np,nf)) else NONE | _ -> NONE)
     | NONE -> NONE) | _ -> NONE`;;
let SOURCE_NEST_CONTAINER = new_definition
 `source_nestContainer ctx c=match source_ctxFind ctx c with SOME(CIIndAll cv caps) ->
   let cs=source_filterMap(\n. source_optionBind(source_ctxFind ctx n)(source_nestCtorEntry c))(caps_ctors caps) in
   (match cs with [] -> SOME(caps_nparams caps,[]) | CONS q rest -> SOME(FST(SND q),MAP(\x. (FST x,SND(SND x)))cs))
   | _ -> NONE`;;
let SOURCE_ROOT_HOLES = new_definition
 `source_rootHoles ctx=MAP(\n. SourceNestHole(SourceNestKey n(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx))(source_ctxNumParams ctx))(source_ctxNames ctx)`;;
let SOURCE_NEST_HOLE_AT = new_definition
 `source_nestHoleAt ctx prog i=if source_ctxNumParams ctx<=i then
   source_nthOption(APPEND(source_rootHoles ctx)(REVERSE prog))(i-source_ctxNumParams ctx) else NONE`;;
let SOURCE_NEST_HOLE_IMG = new_recursive_definition list_RECURSION
 `(!ctx i. source_nestHoleImg ctx [] i=if source_ctxNumParams ctx<=i /\ i<source_hiAt ctx 0 then
    SOME(mkAppN(EConst(source_getDefault(source_ctxNames ctx)(i-source_ctxNumParams ctx)NAnon)(MAP LParam(source_ctxLps ctx)))(source_ctxParams ctx)) else NONE) /\
  (!h prog ctx i. source_nestHoleImg ctx(CONS h prog)i=if i=source_hiAt ctx(LENGTH prog) then
    SOME(mkAppN(EConst(source_keyName(source_holeKey h))(source_keyLevels(source_holeKey h)))
      (MAP(source_replaceFVars(source_nestHoleImg ctx prog))(source_keyArgs(source_holeKey h))))
    else source_nestHoleImg ctx prog i)`;;
let SOURCE_NEST_PHS = new_definition
 `source_nestPhs n=MAP(\i. EFVar i(ESort LZero))(list_of_seq(\i. i)n)`;;
let SOURCE_NEST_CANON_SUB = new_definition
 `source_nestCanonSub(names:kname list)(us:klevel list) n c vs=if vs=us then source_optionMap(\m. EFVar(n+m)(ESort LZero))(source_findIndex c names) else NONE`;;
let SOURCE_NEST_CANON_CREST = new_definition
 `source_nestCanonCrest names us n cty=source_optionMap(source_replaceApps(source_nestCanonSub names us n)0 n)(source_instPisWith(source_nestPhs n)cty)`;;
let SOURCE_NEST_KEY_MAP = new_definition
 `source_nestKeyMap(ds:kexpr list)holes i=if i<LENGTH ds then source_nthOption ds i else source_nthOption holes(i-LENGTH ds)`;;
let SOURCE_NEST_CREST = new_definition
 `source_nestCrest names us ds holes cty=source_optionMap(source_replaceFVars(source_nestKeyMap ds holes))(source_nestCanonCrest names us(LENGTH ds)cty)`;;
let SOURCE_AS_SORT = new_definition
 `source_asSort e=match e with ESort s -> SOME s | _ -> NONE`;;
let SOURCE_NEST_INST_TYPE = new_definition
 `source_nestInstType ctx hi key=
   source_bind(source_unwrap SourceInternal SourceMissingContainer(match source_ctxFind ctx(source_keyName key) with SOME(CIIndAll cv caps) -> SOME cv | _ -> NONE))(\cv.
   source_bind(source_guard(LENGTH(source_keyLevels key)=LENGTH(cv_lparams cv))SourceInvalid SourceContainerLevels)(\unused.
   source_bind(source_guard(~(source_stripPis(LENGTH(source_keyArgs key))(cv_type cv)=NONE))SourceInvalid SourceContainerParameters)(\unused.
   source_bind(source_unwrap SourceInvalid SourceContainerParameters(source_instPisWith(source_keyArgs key)(source_instantiateLevels(cv_lparams cv)(source_keyLevels key)(cv_type cv))))(\ty.
   source_bind(source_unwrap SourceInvalid SourceContainerSort(source_asSort(SND(source_piBinders ty))))(\s.
   source_bind(source_guard(~EX(source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi)(FST(source_piBinders ty)))SourceInvalid SourceContainerIndex)(\unused.
   source_bind(source_liftFueled SourceUniverseMismatch(uc_equiv s(source_ctxSort ctx)))(\ok.
   source_bind(source_guard ok SourceInvalid SourceUniverseMismatch)(\unused. INR(LENGTH(FST(source_piBinders ty)),ty)))))))))`;;
let SOURCE_NEST_HOLES = new_definition
 `source_nestHoles ctx=source_optionMapM(\m. match source_ctxFind ctx(source_getDefault(source_ctxNames ctx)m NAnon) with
   SOME(CIIndAll cv caps) -> source_optionMap(EFVar(source_ctxNumParams ctx+m))(source_instPisWith(source_ctxParams ctx)(cv_type cv))
   | _ -> NONE)(list_of_seq(\i. i)(LENGTH(source_ctxNames ctx)))`;;
let SOURCE_BLOCK_NEST_CTX = new_definition
 `source_blockNestCtx p cvs find=
   source_bind(source_unwrap SourceInternal SourceNoFormer(source_nthOption cvs 0))(\cv0.
   source_bind(source_unwrap SourceInternal SourceFormerTelescope(source_openPisAtFvars(source_bs_nP p)(cv_type cv0)0))(\pq.
   let ctx=SourceNestCtx(source_memberNames p)(source_blockLps p)(source_bs_nP p)(source_blockNIdxs p)(FST pq)(source_bs_resSort p)find in
   source_bind(source_unwrap SourceInternal SourceMissingHole(source_nestHoles ctx))(\holes. INR(ctx,holes))))`;;
let SOURCE_ROOT_HOLES_LENGTH = prove
 (`!ctx. LENGTH(source_rootHoles ctx)=LENGTH(source_ctxNames ctx)`,
  REWRITE_TAC[SOURCE_ROOT_HOLES;LENGTH_MAP]);;
let SOURCE_NEST_CREST_RUN = prove
 (`!names us ds holes cty out. source_nestCrest names us ds holes cty=SOME out <=>
   ?opened. source_instPisWith(source_nestPhs(LENGTH ds))cty=SOME opened /\
    out=source_replaceFVars(source_nestKeyMap ds holes)
      (source_replaceApps(source_nestCanonSub names us(LENGTH ds))0(LENGTH ds)opened)`,
  REWRITE_TAC[SOURCE_NEST_CREST;SOURCE_NEST_CANON_CREST;SOURCE_OPTION_MAP_SOME] THEN MESON_TAC[]);;
let SOURCE_AS_SORT_RUN = prove
 (`!e s. source_asSort e=SOME s <=> e=ESort s`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_AS_SORT;distinctness "option";injectivity "option";distinctness "kexpr";injectivity "kexpr"]);;
let SOURCE_NEST_INST_TYPE_SORT = prove
 (`!ctx hi key ni ty. source_nestInstType ctx hi key=INR(ni,ty) ==>
   ni=LENGTH(FST(source_piBinders ty)) /\
   ?s. SND(source_piBinders ty)=ESort s /\ uc_equiv s(source_ctxSort ctx)=SOME T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_INST_TYPE;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN;
    injectivity "sum";PAIR_EQ;SOURCE_AS_SORT_RUN] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[SOURCE_LIFT_FUELED_TRUE]);;
let SOURCE_NEST_INST_TYPE_UNIVERSE = prove
 (`!ctx hi key ni ty s. source_nestInstType ctx hi key=INR(ni,ty) /\ SND(source_piBinders ty)=ESort s ==>
   !phi. Level_eval phi s=Level_eval phi(source_ctxSort ctx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC UC_EQUIV_SOUND THEN
  MP_TAC(SPECL [`ctx:source_nest_ctx`;`hi:num`;`key:source_nest_key`;`ni:num`;`ty:kexpr`] SOURCE_NEST_INST_TYPE_SORT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_MESON_TAC[injectivity "kexpr"]);;
let source_nest_context_theorems = [
 "SOURCE_ROOT_HOLES_LENGTH",SOURCE_ROOT_HOLES_LENGTH;
 "SOURCE_NEST_CREST_RUN",SOURCE_NEST_CREST_RUN;
 "SOURCE_AS_SORT_RUN",SOURCE_AS_SORT_RUN;
 "SOURCE_NEST_INST_TYPE_SORT",SOURCE_NEST_INST_TYPE_SORT;
 "SOURCE_NEST_INST_TYPE_UNIVERSE",SOURCE_NEST_INST_TYPE_UNIVERSE];;
let ()=List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NEST CONTEXT VERIFIED] %s\n%!" name)source_nest_context_theorems;;
