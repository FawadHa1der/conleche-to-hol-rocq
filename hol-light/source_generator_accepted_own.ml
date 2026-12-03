(* Own-class arities come from the executed former and context stages.
   They are the same raw telescopes retained in the constructed datum. *)
open Con_leche;;
open Source_generator_own_former;;
open Source_recorded_lfp_signature;;
open Source_ctor_position_metadata;;
open Source_recorded_lfp_data;;
open Source_stored_lfp_data;;
open Source_former_parameters;;
open Source_accepted_candidate;;
open Source_block_metadata;;
open Source_slot_order;;
let SOURCE_ACCEPTED_OWN_DATUM_COUNTS = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws outs D m.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   D=source_recordedLfpData S cval env ctx iws p1 outs /\ m<LENGTH(source_ctxNames ctx) ==>
   LENGTH(source_lfpParams D)=source_bs_nP p1 /\
   LENGTH(source_lfpIndices D m)=source_ms_nIdx(source_blockMemberAt p1 m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;
    `p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`m:num`]SOURCE_ACCEPTED_CTOR_POSITION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `cv:constant_val` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;`p:source_block_shape`;
    `isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `iws:(kname->num)->num->num`;`outs:((source_nest_kind list#kexpr)list)list`]SOURCE_RECORDED_LFP_PARAMETER_COUNT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_INDICES] THEN ASM_MESON_TAC[]);;
let SOURCE_ACCEPTED_OWN_MAJOR_COUNTS = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws outs D next ctors pfvs fvs mty n us t major.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   D=source_recordedLfpData S cval env ctx iws p1 outs /\
   getAppFn mty=EConst n us /\ source_findIndex n(source_memberNames p1)=SOME t /\
   source_targetMajorOf next p1 ctors pfvs fvs mty=INR major /\ source_bs_nP p1<=LENGTH fvs ==>
   source_majorMember major=SOME t /\ source_majorLevels major=MAP LParam(source_blockLps p1) /\
   LENGTH(source_majorArgs major)=LENGTH(source_lfpParams D) /\
   source_majorNumIndices major=LENGTH(source_lfpIndices D t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxNames ctx=source_memberNames p1` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_LAYOUT];ALL_TAC] THEN
  SUBGOAL_THEN `t<LENGTH(source_ctxNames ctx)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FIND_INDEX_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`next:kenv`;`p1:source_block_shape`;`ctors:((constant_val#num)list)list`;`pfvs:kexpr list`;
    `fvs:kexpr list`;`mty:kexpr`;`n:kname`;`us:klevel list`;`t:num`;`major:source_target_major`]
    SOURCE_TARGET_OWN_MAJOR_METADATA) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `ms:source_member_shape`(X_CHOOSE_THEN `cs:(constant_val#num)list` STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `source_blockMemberAt p1 t=ms` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_MEMBER_AT;SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;`p:source_block_shape`;
    `isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `iws:(kname->num)->num->num`;`outs:((source_nest_kind list#kexpr)list)list`;`D:source_lfp_datum`;`t:num`]
    SOURCE_ACCEPTED_OWN_DATUM_COUNTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_TAKE_LENGTH_EQ] THEN ASM_MESON_TAC[]);;
let source_generator_accepted_own_theorems=[
 "SOURCE_ACCEPTED_OWN_DATUM_COUNTS",SOURCE_ACCEPTED_OWN_DATUM_COUNTS;
 "SOURCE_ACCEPTED_OWN_MAJOR_COUNTS",SOURCE_ACCEPTED_OWN_MAJOR_COUNTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATOR ACCEPTED OWN VERIFIED] %s\n%!" name)source_generator_accepted_own_theorems;;
