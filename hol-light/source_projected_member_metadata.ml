(* Exact recognized universe lists and actual member positions supply the
   common projection used by constructor and former value construction. *)
open Con_leche;;
open Source_block_levels;;
open Source_projected_former_value;;
let SOURCE_FIND_INDEX_NTH = prove
 (`!names:kname list. !c m. source_findIndex c names=SOME m ==> source_nthOption names m=SOME c`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_FIND_INDEX;distinctness "option"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FIND_INDEX] THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[injectivity "option"] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[SOURCE_NTH_OPTION_CONS];ALL_TAC] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `j:num` ASSUME_TAC)(ISPEC `source_findIndex(c:kname)(t:kname list)`(cases "option")) THEN
  ASM_REWRITE_TAC[distinctness "option";injectivity "option"] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[SOURCE_NTH_OPTION_CONS] THEN ASM_MESON_TAC[]);;
let SOURCE_ACCEPTED_MEMBER_INDEX = prove
 (`!r env p isRec out cvs p1 ctx hs c m.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_findIndex c(source_ctxNames ctx)=SOME m ==>
   ?cv. source_nthOption cvs m=SOME cv /\ cv_name cv=c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MAP cv_name cvs=source_ctxNames ctx` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_NAMES;SOURCE_ACCEPTED_CONTEXT_LAYOUT];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(MAP cv_name cvs)m=SOME c` MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_FIND_INDEX_NTH THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP_SOME] THEN MESON_TAC[]]);;
let SOURCE_BLOCK_SORT_LEVELS = prove
 (`!p s. source_blockLps(source_blockWithSort p s)=source_blockLps p`,
  REWRITE_TAC[SOURCE_BLOCK_LPS;SOURCE_BLOCK_SORT_FIELDS]);;
let SOURCE_BLOCK_INDS_LEVELS = prove
 (`!r env p isRec out cvs p1 cv. source_blockLevelParams p /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ MEM cv cvs ==>
   cv_lparams cv=source_blockLps p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
    `cvs:constant_val list`;`p1:source_block_shape`;`cv:constant_val`]SOURCE_BLOCK_INDS_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ms:source_member_shape`(X_CHOOSE_THEN `s:klevel` STRIP_ASSUME_TAC)) THEN
  ASM_MESON_TAC[SOURCE_BLOCK_FORMER_SIGNATURE;SOURCE_BLOCK_LEVEL_PARAMS;ALL_MEM]);;
let SOURCE_ACCEPTED_MEMBER_LEVELS = prove
 (`!r env p isRec out cvs p1 ctx hs cv. source_blockLevelParams p /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ MEM cv cvs ==>
   cv_lparams cv=source_ctxLps ctx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `cv_lparams cv=source_blockLps p` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_LEVELS];ALL_TAC] THEN
  SUBGOAL_THEN `source_blockLps p1=source_blockLps p` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN;SOURCE_BLOCK_SORT_LEVELS];ALL_TAC] THEN
  UNDISCH_TAC `source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs)` THEN
  REWRITE_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_CTXLPS]);;
let source_projected_member_metadata_theorems=[
 "SOURCE_FIND_INDEX_NTH",SOURCE_FIND_INDEX_NTH;
 "SOURCE_ACCEPTED_MEMBER_INDEX",SOURCE_ACCEPTED_MEMBER_INDEX;
 "SOURCE_BLOCK_SORT_LEVELS",SOURCE_BLOCK_SORT_LEVELS;
 "SOURCE_BLOCK_INDS_LEVELS",SOURCE_BLOCK_INDS_LEVELS;
 "SOURCE_ACCEPTED_MEMBER_LEVELS",SOURCE_ACCEPTED_MEMBER_LEVELS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PROJECTED MEMBER METADATA VERIFIED] %s\n%!" name)source_projected_member_metadata_theorems;;
