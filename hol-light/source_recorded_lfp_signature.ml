(* Every retained raw former signature comes from the executed accepted
   telescope, including its own result sort and exact capability lists. *)
open Con_leche;;
open Source_stored_lfp_signature;;
open Source_recorded_lfp_data;;
open Source_accepted_stored_lfp;;
open Source_projected_member_metadata;;
let SOURCE_ACCEPTED_STORED_FIRST = prove
 (`!r env p isRec out cvs p1. source_checkBlockInds r env p isRec=INR(out,cvs,p1) ==>
   ?first. source_nthOption cvs 0=SOME first`,
  REWRITE_TAC[SOURCE_BLOCK_INDS_RUN] THEN MESON_TAC[SOURCE_NTH_OPTION_CONS]);;
let SOURCE_ACCEPTED_STORED_POSITION = prove
 (`!r env p isRec out cvs p1 ctx hs m n.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ source_nthOption(source_ctxNames ctx)m=SOME n ==>
   ?cv. source_nthOption cvs m=SOME cv /\ n=cv_name cv /\
    m<LENGTH(source_ctxNames ctx) /\ source_contextFormer ctx m=cv /\
    source_ctxFind ctx(source_getDefault(source_ctxNames ctx)m NAnon)=SOME(CIIndAll cv(source_blockCapsAt p1 m isRec)) /\
    Env_find out n=SOME(CIIndAll cv(source_blockCapsAt p1 m isRec))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MAP cv_name cvs=source_ctxNames ctx /\ source_ctxFind ctx=Env_find out` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_NAMES;SOURCE_ACCEPTED_CONTEXT_LAYOUT];ALL_TAC] THEN
  UNDISCH_TAC `source_nthOption(source_ctxNames ctx)m=SOME n` THEN
  ONCE_REWRITE_TAC[GSYM(ASSUME `MAP cv_name cvs=source_ctxNames ctx`)] THEN
  REWRITE_TAC[SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val` STRIP_ASSUME_TAC) THEN EXISTS_TAC `cv:constant_val` THEN
  SUBGOAL_THEN `m<LENGTH(source_ctxNames ctx) /\
   source_ctxFind ctx(source_getDefault(source_ctxNames ctx)m NAnon)=SOME(CIIndAll cv(source_blockCapsAt p1 m isRec))`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_POSITION];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTEXT_FORMER_FOUND];
    ASM_MESON_TAC[SOURCE_ACCEPTED_FORMER_VALUE]]);;
let SOURCE_RECORDED_LFP_PARAMETER_COUNT = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws outs.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) ==>
   LENGTH(source_lfpParams(source_recordedLfpData S cval env ctx iws p1 outs))=source_ctxNumParams ctx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?first. source_nthOption(cvs:constant_val list)0=SOME first` (X_CHOOSE_THEN `first:constant_val` ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_STORED_FIRST];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpParams(source_recordedLfpData S cval env ctx iws p1 outs)=
   source_formerParameters(source_bs_nP p)first` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_STORED_LFP_PARAMETERS];ALL_TAC] THEN
  SUBGOAL_THEN `?ms s. source_checkBlockTele r env(source_bs_nP p)ms=INR(first,s)`
   (X_CHOOSE_THEN `ms:source_member_shape`(X_CHOOSE_THEN `s:klevel` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_INDEX];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_STORED_FORMER_TELESCOPE;SOURCE_ACCEPTED_CONTEXT_LAYOUT]);;
let SOURCE_RECORDED_LFP_FORMER_SYNTAX = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws outs.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) ==>
   source_lfpFormerSyntax(source_recordedLfpData S cval env ctx iws p1 outs)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxNames ctx=source_memberNames p1 /\ source_ctxNumParams ctx=source_bs_nP p1`
   STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
     `cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`]SOURCE_ACCEPTED_CONTEXT_LAYOUT) THEN
    MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
     `cvs:constant_val list`;`p1:source_block_shape`]SOURCE_BLOCK_INDS_PARAMETER_COUNT) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_lfpParams(source_recordedLfpData S cval env ctx iws p1 outs))=source_ctxNumParams ctx`
   ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;`p:source_block_shape`;
     `isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
     `iws:(kname->num)->num->num`;`outs:((source_nest_kind list#kexpr)list)list`]SOURCE_RECORDED_LFP_PARAMETER_COUNT) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LFP_FORMER_SYNTAX;CONJUNCT1(SPEC_ALL SOURCE_RECORDED_LFP_RAW)] THEN
  MAP_EVERY X_GEN_TAC[`m:num`;`n:kname`] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
   `cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`m:num`;`n:kname`]
   SOURCE_ACCEPTED_STORED_POSITION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?ms. MEM ms(source_bs_members p) /\
    source_checkBlockTele r env(source_ctxNumParams ctx)ms=INR(cv,source_formerSort cv) /\
    (!phi. Level_eval phi(source_formerSort cv)=Level_eval phi(source_ctxSort ctx))`
   (X_CHOOSE_THEN `ms:source_member_shape` STRIP_ASSUME_TAC) THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
     `cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`m:num`;
     `cv:constant_val`;`source_blockCapsAt p1 m isRec`]SOURCE_CHECKED_FORMER_RUN) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`cv:constant_val`;`source_blockCapsAt p1 m isRec`] THEN
  REWRITE_TAC[SOURCE_LFP_FORMER_ENTRY] THEN
  ONCE_REWRITE_TAC[ASSUME `LENGTH(source_lfpParams(source_recordedLfpData S cval env ctx iws p1 outs))=source_ctxNumParams ctx`] THEN
  ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_NAMES;SOURCE_LFP_CTORNAMES;
   SOURCE_LFP_OWNPARAMS;SOURCE_LFP_INDICES;SOURCE_LFP_LEVEL;SOURCE_LFP_SORT;SOURCE_LFP_FROZENENV;SOURCE_CONTEXT_INDICES;
   SOURCE_BLOCK_CAPS_COMMON] THEN
  ASM_MESON_TAC[SOURCE_STORED_FORMER_TELESCOPE;SOURCE_BLOCK_FORMER_CHECKED;SOURCE_CHECK_CONSTANT_SCOPE;SOURCE_CHECK_CONSTANT_RUN]);;
let SOURCE_RECORDED_LFP_LEVEL_PARAMS = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws outs.
   source_blockLevelParams p /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_nameNodup(source_memberNames p) /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) ==>
   source_lfpLevelParams(source_recordedLfpData S cval env ctx iws p1 outs)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_LFP_LEVEL_PARAMS;CONJUNCT1(SPEC_ALL SOURCE_RECORDED_LFP_RAW)] THEN
  MAP_EVERY X_GEN_TAC[`m:num`;`n:kname`] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
   `cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`m:num`;`n:kname`]
   SOURCE_ACCEPTED_STORED_POSITION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC[`cv:constant_val`;`source_blockCapsAt p1 m isRec`] THEN
  ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_LPARAMS] THEN
  MATCH_MP_TAC SOURCE_ACCEPTED_MEMBER_LEVELS THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
   `cvs:constant_val list`;`p1:source_block_shape`;`hs:kexpr list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL]);;
let source_recorded_lfp_signature_theorems=[
 "SOURCE_ACCEPTED_STORED_FIRST",SOURCE_ACCEPTED_STORED_FIRST;
 "SOURCE_ACCEPTED_STORED_POSITION",SOURCE_ACCEPTED_STORED_POSITION;
 "SOURCE_RECORDED_LFP_PARAMETER_COUNT",SOURCE_RECORDED_LFP_PARAMETER_COUNT;
 "SOURCE_RECORDED_LFP_FORMER_SYNTAX",SOURCE_RECORDED_LFP_FORMER_SYNTAX;
 "SOURCE_RECORDED_LFP_LEVEL_PARAMS",SOURCE_RECORDED_LFP_LEVEL_PARAMS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORDED LFP SIGNATURE VERIFIED] %s\n%!" name)source_recorded_lfp_signature_theorems;;
