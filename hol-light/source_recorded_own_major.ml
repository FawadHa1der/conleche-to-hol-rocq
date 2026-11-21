(* A current-block generated major selects the newly constructed datum
   and exactly its source member and constructor row. *)
open Con_leche;;
open Source_stored_current_datum;;
open Source_group_image_frame;;
open Source_major_ctor_source;;
open Source_recorded_lfp_signature;;
open Source_ctor_position_metadata;;
let SOURCE_RECORDED_OWN_MAJOR = prove
 (`!S cval env blocks r p isRec out cvs p1 ctx hs iws outs D css sorts major i.
   source_lfpFormerRecords S env cval blocks /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_nameNodup(source_memberNames p) /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_checkBlockCtors r out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   D=source_recordedLfpData S cval env ctx iws p1 outs /\ source_majorCtorSource out p1 css major /\
   source_majorMember major=SOME i ==>
   source_storedDatum(APPEND blocks[D])(source_majorInd major)=D /\
   source_lfpMember D(source_majorInd major)=i /\ i<LENGTH(source_ctxNames ctx) /\
   source_majorCtors major=source_ms_ctors(source_blockMemberAt p1 i) /\
   LENGTH(source_lfpParams D)=source_bs_nP p1 /\
   LENGTH(source_lfpIndices D i)=source_ms_nIdx(source_blockMemberAt p1 i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_majorCtorSource out p1 css major` THEN
  REWRITE_TAC[SOURCE_MAJOR_CTOR_SOURCE;ASSUME `source_majorMember major=SOME i`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxNames ctx=source_memberNames p1 /\ source_nameNodup(source_ctxNames ctx)`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_LAYOUT;SOURCE_BLOCK_INDS_NAMES];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpNames D=source_ctxNames ctx` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_NAMES];ALL_TAC] THEN
  SUBGOAL_THEN `i<LENGTH(source_ctxNames ctx) /\ MEM(source_majorInd major)(source_ctxNames ctx)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  SUBGOAL_THEN `source_storedDatum(APPEND blocks[D])(source_majorInd major)=D` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;
      `r:source_calls`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;
      `ctx:source_nest_ctx`;`hs:kexpr list`;`iws:(kname->num)->num->num`;`outs:((source_nest_kind list#kexpr)list)list`;
      `source_majorInd major`]SOURCE_ACCEPTED_CURRENT_DATUM) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpMember D(source_majorInd major)=i` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_MEMBER_EXACT THEN
    REWRITE_TAC[ASSUME `source_lfpNames D=source_ctxNames ctx`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `css=MAP source_ms_ctors(source_bs_members p1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CTOR_ROWS_EXACT];ALL_TAC] THEN
  SUBGOAL_THEN `source_majorCtors major=source_ms_ctors(source_blockMemberAt p1 i)` ASSUME_TAC THENL
   [UNDISCH_TAC `source_nthOption(css:((constant_val#num)list)list)i=SOME(source_majorCtors major)` THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP_SOME] THEN
    DISCH_THEN(X_CHOOSE_THEN `ms:source_member_shape` STRIP_ASSUME_TAC) THEN
    ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;SOURCE_BLOCK_MEMBER_AT];ALL_TAC] THEN
  REWRITE_TAC[ASSUME `source_storedDatum(APPEND blocks[D])(source_majorInd major)=D`;
    ASSUME `source_lfpMember D(source_majorInd major)=i`;ASSUME `i<LENGTH(source_ctxNames ctx)`;
    ASSUME `source_majorCtors major=source_ms_ctors(source_blockMemberAt p1 i)`] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;
    `p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`i:num`]SOURCE_ACCEPTED_CTOR_POSITION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `cv:constant_val` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;`p:source_block_shape`;
    `isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `iws:(kname->num)->num->num`;`outs:((source_nest_kind list#kexpr)list)list`]SOURCE_RECORDED_LFP_PARAMETER_COUNT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_INDICES]);;
let source_recorded_own_major_theorems=["SOURCE_RECORDED_OWN_MAJOR",SOURCE_RECORDED_OWN_MAJOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORDED OWN MAJOR VERIFIED] %s\n%!" name)source_recorded_own_major_theorems;;
