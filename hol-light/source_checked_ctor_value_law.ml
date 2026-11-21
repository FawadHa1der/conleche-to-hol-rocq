(* Successful raw constructor checks supply the common-parameter transport
   used by exact constructor computation. No parameter-fit law is assumed. *)
open Con_leche;;
open Source_recorded_ctor_value_law;;
open Source_ctor_parameter_transport;;
open Source_ctor_accepted_calls;;
open Source_recorded_lfp_signature;;
let SOURCE_CHECKED_CTOR_COMMON_PARAMETERS = prove
 (`!S cval env next out r p isRec cvs p1 ctx hs css sorts iws outs m j cv nf phi values.
   SetTheory S /\ GradedTransfer S cval env next out /\
   source_callsSound S cval env phi r /\ source_callsSound S next out phi r /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockLevelParams p /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_checkBlockCtors r out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_ms_ctors(source_blockMemberAt p1 m))j=SOME(cv,nf) ==>
   (source_spineFit S next out phi(\i. st_empty S)(source_formerParameters(source_ctxNumParams ctx)cv)values <=>
    source_spineFit S cval env phi(\i. st_empty S)(source_lfpParams(source_recordedLfpData S cval env ctx iws p1 outs))values)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;
    `p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`css:((constant_val#num)list)list`;
    `sorts:((klevel list)list)list`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`]SOURCE_ACCEPTED_CTOR_CALL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cvTa:constant_val`(X_CHOOSE_THEN `checked:constant_val#klevel list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `?first. source_nthOption(cvs:constant_val list)0=SOME first`
    (X_CHOOSE_THEN `first:constant_val` ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_STORED_FIRST];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpParams(source_recordedLfpData S cval env ctx iws p1 outs)=source_formerParameters(source_bs_nP p)first`
    SUBST1_TAC THENL [ASM_MESON_TAC[SOURCE_ACCEPTED_STORED_LFP_PARAMETERS];ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxNumParams ctx=source_bs_nP p` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_LAYOUT];ALL_TAC] THEN
  ONCE_REWRITE_TAC[ASSUME `source_ctxNumParams ctx=source_bs_nP p`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `source_ctxNumParams ctx=source_bs_nP p`]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`next:kname->(kname->num)->V`;`out:kenv`;`phi:kname->num`;
    `r:source_calls`;`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`;`p1:source_block_shape`;
    `first:constant_val`;`cvTa:constant_val`;`cv_name(source_ms_cvT(source_blockMemberAt p1 m))`;`source_ctxLps ctx`;
    `LENGTH(source_contextIndices ctx m)`;`source_bs_resSort p1`;`source_bs_isProp p1`;`source_bs_large p1`;
    `cv:constant_val`;`nf:num`;`checked:constant_val#klevel list`;`\i:num. st_empty S`;`values:V list`]SOURCE_CTOR_PARAMETERS_TO_FIRST) THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_CHECKED_RECORDED_CTOR_VALUE = prove
 (`!S cval env next out r p isRec cvs p1 ctx hs css sorts iws outs m j cv nf ks closed.
   SetTheory S /\ GradedTransfer S cval env next out /\
   (!phi. source_callsSound S cval env phi r) /\ (!phi. source_callsSound S next out phi r) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockLevelParams p /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_checkBlockCtors r out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_ms_ctors(source_blockMemberAt p1 m))j=SOME(cv,nf) /\
   source_nthOption(source_getDefault outs m[])j=SOME(ks,closed) ==>
   source_lfpCtorValue S(source_recordedLfpData S cval env ctx iws p1 outs)m j cv
    (source_namedRecordedCtor S cval env next out ctx iws p1 outs cv nf j closed)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_RECORDED_NAMED_CTOR_VALUE THEN
  EXISTS_TAC `ks:source_nest_kind list` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC[`phi:kname->num`;`values:V list`] THEN DISCH_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_CHECKED_CTOR_COMMON_PARAMETERS)))SOURCE_CHECKED_CTOR_COMMON_PARAMETERS) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let source_checked_ctor_value_law_theorems=[
 "SOURCE_CHECKED_CTOR_COMMON_PARAMETERS",SOURCE_CHECKED_CTOR_COMMON_PARAMETERS;
 "SOURCE_CHECKED_RECORDED_CTOR_VALUE",SOURCE_CHECKED_RECORDED_CTOR_VALUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CHECKED CTOR VALUE LAW VERIFIED] %s\n%!" name)source_checked_ctor_value_law_theorems;;
