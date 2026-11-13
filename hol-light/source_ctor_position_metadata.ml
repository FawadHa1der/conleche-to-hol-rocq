(* Positional metadata is extracted from the accepted former and constructor
   lists; no extra guard is imposed on the source checker. *)
open Con_leche;;
open Source_ctor_check_origins;;
open Source_root_ctor_origins;;
let SOURCE_NTH_FIND_INDEX = prove
 (`!names:kname list. !c m. source_nameNodup names /\ source_nthOption names m=SOME c ==>
   source_findIndex c names=SOME m`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_NTH_OPTION_RUN;LENGTH;LT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)(SPEC `m:num` num_CASES) THEN
  REWRITE_TAC[SOURCE_NAME_NODUP;SOURCE_NTH_OPTION_CONS;injectivity "option"] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_FIND_INDEX];
    SUBGOAL_THEN `~(c:kname=h)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_FIND_INDEX] THEN
    SUBGOAL_THEN `source_findIndex(c:kname)(t:kname list)=SOME(n:num)` SUBST1_TAC THENL [ASM_MESON_TAC[];REWRITE_TAC[]]]);;
let SOURCE_ACCEPTED_CTOR_POSITION = prove
 (`!r env p isRec out cvs p1 ctx hs m.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ m<LENGTH(source_ctxNames ctx) ==>
   ?cvTa. source_nthOption cvs m=SOME cvTa /\ MEM cvTa cvs /\
    MEM(source_blockMemberAt p1 m,cvTa)(source_zip(source_bs_members p1)cvs) /\
    source_findIndex(cv_name(source_ms_cvT(source_blockMemberAt p1 m)))(source_ctxNames ctx)=SOME m /\
    source_ctxNumParams ctx=source_bs_nP p1 /\ source_ctxLps ctx=source_blockLps p1 /\
    LENGTH(source_contextIndices ctx m)=source_ms_nIdx(source_blockMemberAt p1 m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxNames ctx=source_memberNames p1 /\ MAP cv_name cvs=source_ctxNames ctx /\
    source_nameNodup(source_ctxNames ctx)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_NAMES;SOURCE_ACCEPTED_CONTEXT_LAYOUT];ALL_TAC] THEN
  SUBGOAL_THEN `m<LENGTH(cvs:constant_val list) /\ m<LENGTH(source_bs_members p1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_MEMBER_NAMES;LENGTH_MAP];ALL_TAC] THEN
  EXISTS_TAC `EL m(cvs:constant_val list)` THEN
  SUBGOAL_THEN `source_nthOption(cvs:constant_val list)m=SOME(EL m cvs) /\
    source_nthOption(source_bs_members p1)m=SOME(source_blockMemberAt p1 m)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_NTH_OPTION_RUN;SOURCE_BLOCK_MEMBER_AT];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[MEM_EL];
    MP_TAC(ISPECL[`source_bs_members p1`;`cvs:constant_val list`;`m:num`;
     `source_blockMemberAt p1 m`;`EL m(cvs:constant_val list)`]SOURCE_NTH_OPTION_ZIP) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];
    MATCH_MP_TAC SOURCE_NTH_FIND_INDEX THEN CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_BLOCK_MEMBER_NAMES;SOURCE_NTH_OPTION_RUN;LENGTH_MAP;EL_MAP;SOURCE_BLOCK_MEMBER_AT];
    ASM_MESON_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN;SOURCE_CTXNUMPARAMS];
    ASM_MESON_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN;SOURCE_CTXLPS];
    MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
      `cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`m:num`;
      `EL m(cvs:constant_val list)`]SOURCE_ACCEPTED_CONTEXT_POSITION) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `source_ctxNumParams ctx=source_bs_nP p1` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN;SOURCE_CTXNUMPARAMS];ALL_TAC] THEN
    SUBGOAL_THEN `source_contextIndices ctx m=source_formerIndices(source_bs_nP p1)(EL m cvs)` SUBST1_TAC THENL
     [ASM_MESON_TAC[SOURCE_CONTEXT_FORMER_FOUND];ALL_TAC] THEN
    MATCH_MP_TAC SOURCE_BLOCK_INDS_INDEX_LENGTH THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`] THEN ASM_REWRITE_TAC[]]);;
let source_ctor_position_metadata_theorems=[
 "SOURCE_NTH_FIND_INDEX",SOURCE_NTH_FIND_INDEX;
 "SOURCE_ACCEPTED_CTOR_POSITION",SOURCE_ACCEPTED_CTOR_POSITION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR POSITION METADATA VERIFIED] %s\n%!" name)source_ctor_position_metadata_theorems;;
