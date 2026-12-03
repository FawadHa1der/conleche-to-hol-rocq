(* A table-producing source row selects the current recorded member and
   the exact installed former/constructor metadata.  No semantic field or
   projection-typing premise is supplied by the caller. *)
open Con_leche;;
open Source_nest_records;;
open Source_projection_checked_rows;;
open Source_minor_selection;;
open Source_pass_former_caps;;
open Source_pass_ctor_metadata;;
open Source_ctor_installed_values;;
open Source_ctor_model_fold;;
open Source_ctor_position_metadata;;
open Source_recorded_lfp_data;;
open Source_stored_lfp_data;;
open Source_ctor_entry_records;;
open Source_block_bindings;;
open Source_nest_context;;
open Source_block_shape;;
open Source_block_metadata;;
open Source_canonical_context;;
open Source_block_telescope;;
open Source_former_results;;
open Source_block_formers;;
open Source_constructor_indices;;
open Source_eta_names_block;;
let SOURCE_PASS_TABLE_ROW_METADATA = prove
 (`!S priorval base r p isRec q ctx hs iws outs D ms cv nf sorts.
   source_checkBlockPass r base p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx(source_passShape q)(source_passFormers q)
    (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,hs) /\
   D=source_recordedLfpData S priorval(source_flattenEnv base)ctx iws(source_passShape q)outs /\
   MEM(ms,[(cv,nf)],[sorts])
    (source_zip(source_bs_members(source_passShape q))
      (source_zip(source_passCtors q)(source_passSorts q))) /\ source_ms_nIdx ms=0 ==>
   ?m fcv cvTa.
    source_nthOption(source_lfpNames D)m=SOME(cv_name(source_ms_cvT ms)) /\
    source_lfpIndices D m=[] /\ source_blockLps(source_passShape q)=source_lfpLparams D /\
    (!phi. source_lfpLevel D phi=Level_eval phi(source_bs_resSort(source_passShape q))) /\
    (source_bs_isProp(source_passShape q) <=> uc_equiv(source_bs_resSort(source_passShape q))LZero=SOME T) /\
    Env_find(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)
      (source_flattenEnv(source_passEnv q)))(cv_name(source_ms_cvT ms))=
      SOME(CIIndAll fcv(source_blockCapsAt(source_passShape q)m isRec)) /\
    caps_ctors(source_blockCapsAt(source_passShape q)m isRec)=[cv_name cv] /\
    Env_find(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)
      (source_flattenEnv(source_passEnv q)))(cv_name cv)=
      SOME(CICtor cv(source_bs_nP(source_passShape q))nf) /\
    source_checkSumCtor r(source_flattenEnv(source_passEnv q))(source_flattenEnv(source_passEnv q))
     (cv_name(source_ms_cvT ms))(source_blockLps(source_passShape q))(source_bs_nP(source_passShape q))
     (source_ms_nIdx ms)(source_bs_resSort(source_passShape q))(source_bs_isProp(source_passShape q))
     (source_bs_large(source_passShape q))cv nf cvTa=INR(cv,sorts)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?m. source_nthOption
    (source_zip(source_bs_members(source_passShape q))
      (source_zip(source_passCtors q)(source_passSorts q)))m=
       SOME(ms:source_member_shape,[(cv:constant_val,nf:num)],[sorts:klevel list])`
    (X_CHOOSE_TAC `m:num`) THENL
   [ASM_MESON_TAC[MEM_EXISTS_EL;SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_bs_members(source_passShape q))m=SOME ms /\
    source_nthOption(source_passCtors q)m=SOME[(cv,nf)] /\
    source_nthOption(source_passSorts q)m=SOME[sorts]` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_ZIP_IFF];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`base:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_CTOR_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `env:kenv` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(source_bs_isProp(source_passShape q) <=>
    uc_equiv(source_bs_resSort(source_passShape q))LZero=SOME T)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_checkBlockInds r(source_flattenEnv base)p isRec=INR(env,source_passFormers q,source_passShape q)`) THEN
    REWRITE_TAC[SOURCE_BLOCK_INDS_RUN] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[SOURCE_BLOCK_SORT_FIELDS];ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxNames ctx=source_memberNames(source_passShape q) /\
    source_ctxLps ctx=source_blockLps(source_passShape q) /\
    source_ctxSort ctx=source_bs_resSort(source_passShape q)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_blockNestCtx(source_passShape q)(source_passFormers q)
      (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,hs)`) THEN
    REWRITE_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[SOURCE_CTXNAMES;SOURCE_CTXLPS;SOURCE_CTXSORT];ALL_TAC] THEN
  SUBGOAL_THEN `source_blockMemberAt(source_passShape q)m=ms /\ m<LENGTH(source_ctxNames ctx)`
    STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `source_nthOption(source_bs_members(source_passShape q))m=SOME ms` THEN
    ASM_SIMP_TAC[SOURCE_NTH_OPTION_RUN;SOURCE_BLOCK_MEMBER_AT;SOURCE_BLOCK_MEMBER_NAMES;LENGTH_MAP];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_memberNames(source_passShape q))m=SOME(cv_name(source_ms_cvT ms))`
    ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_BLOCK_MEMBER_NAMES;SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`source_flattenEnv base`;`p:source_block_shape`;`isRec:bool`;`env:kenv`;
    `source_passFormers q`;`source_passShape q`;`ctx:source_nest_ctx`;`hs:kexpr list`;`m:num`]
    SOURCE_ACCEPTED_CTOR_POSITION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `atFormer:constant_val` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_contextIndices ctx m=[]` ASSUME_TAC THENL
   [ASM_MESON_TAC[LENGTH_EQ_NIL];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_bs_members(source_passShape q))=LENGTH(source_passFormers q)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_NAMES;SOURCE_BLOCK_MEMBER_NAMES;LENGTH_MAP];ALL_TAC] THEN
  SUBGOAL_THEN `source_passCtors q=MAP source_ms_ctors(source_bs_members(source_passShape q))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`env:kenv`;`source_passShape q`;
      `source_passFormers q`;`(source_passCtors q,source_passSorts q)`]SOURCE_CHECKED_CTOR_ROWS) THEN
    ASM_REWRITE_TAC[FST];ALL_TAC] THEN
  SUBGOAL_THEN `source_ms_ctors ms=[(cv:constant_val,nf:num)]` ASSUME_TAC THENL
   [UNDISCH_TAC `source_nthOption(source_passCtors q)m=SOME[(cv,nf)]` THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP;injectivity "option"];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`base:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `m:num`;`cv_name(source_ms_cvT ms)`;`source_bs_nP(source_passShape q)`]SOURCE_PASS_FORMER_NAME_CAPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `fcv:constant_val`) THEN
  MP_TAC(SPECL[`r:source_calls`;`base:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `ms:source_member_shape`;`cv:constant_val`;`nf:num`;`sorts:klevel list`]SOURCE_BLOCK_PASS_TABLE_ROW_CHECK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cvTa:constant_val` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_flat(source_passCtors q)=source_allCtors p` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_PASS_CTOR_NAMES];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(cv:constant_val,nf:num)(source_flat(source_passCtors q))` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_FLAT_MEMBER] THEN EXISTS_TAC `[(cv:constant_val,nf:num)]` THEN
    REWRITE_TAC[MEM] THEN ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)
      (source_flattenEnv(source_passEnv q)))(cv_name cv)=SOME(CICtor cv(source_bs_nP(source_passShape q))nf)`
    ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_BLOCK_CTORS_FLAT] THEN MATCH_MP_TAC SOURCE_CTORS_LOOKUP_MEMBER THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`m:num`;`fcv:constant_val`;`cvTa:constant_val`] THEN
  ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_NAMES;SOURCE_LFP_INDICES;SOURCE_LFP_LPARAMS;
    SOURCE_LFP_LEVEL;SOURCE_LFP_SORT;SOURCE_BLOCK_CAPS_COMMON;MAP;FST]);;
let source_projection_pass_row_metadata_theorems=["SOURCE_PASS_TABLE_ROW_METADATA",SOURCE_PASS_TABLE_ROW_METADATA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION PASS ROW METADATA VERIFIED] %s\n%!" name)source_projection_pass_row_metadata_theorems;;
