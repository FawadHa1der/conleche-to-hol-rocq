(* Canonical index domains are read from the declarations visible in the
   actual temporary former environment. Their semantic premises follow
   from successful former checking and parameter agreement. *)
open Con_leche;;
open Source_accepted_context;;
open Source_former_lookup;;
open Source_former_opening;;
let SOURCE_CONTEXT_FORMER = new_definition
 `source_contextFormer ctx m=match source_ctxFind ctx(source_getDefault(source_ctxNames ctx)m NAnon) with
   SOME(CIIndAll cv caps) -> cv | _ -> MK_constant_val NAnon [](ESort LZero)`;;
let SOURCE_CONTEXT_INDICES = new_definition
 `source_contextIndices ctx m=source_formerIndices(source_ctxNumParams ctx)(source_contextFormer ctx m)`;;
let SOURCE_CONTEXT_FORMER_FOUND = prove
 (`!ctx m cv caps. source_ctxFind ctx(source_getDefault(source_ctxNames ctx)m NAnon)=SOME(CIIndAll cv caps) ==>
   source_contextFormer ctx m=cv /\ source_contextIndices ctx m=source_formerIndices(source_ctxNumParams ctx)cv`,
  SIMP_TAC[SOURCE_CONTEXT_FORMER;SOURCE_CONTEXT_INDICES]);;
let SOURCE_ACCEPTED_CONTEXT_LAYOUT = prove
 (`!r env p isRec out cvs p1 ctx hs. source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) ==>
   source_ctxNumParams ctx=source_bs_nP p /\ source_ctxNames ctx=source_memberNames p1 /\
   source_ctxFind ctx=Env_find out /\ source_ctxSort ctx=source_bs_resSort p1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CTXNUMPARAMS;SOURCE_CTXNAMES;SOURCE_CTXFIND;SOURCE_CTXSORT] THEN
  ASM_MESON_TAC[SOURCE_BLOCK_INDS_PARAMETER_COUNT]);;
let SOURCE_ACCEPTED_CONTEXT_FIELDS = prove
 (`!S cval env phi r p isRec out cvs p1 first ctx hs base values m cv caps.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\
   source_nthOption cvs 0=SOME first /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_spineFit S cval env phi base(source_formerParameters(source_bs_nP p)first)values /\
   m<LENGTH(source_ctxNames ctx) /\
   source_ctxFind ctx(source_getDefault(source_ctxNames ctx)m NAnon)=SOME(CIIndAll cv caps) ==>
   ?opened tail fs s. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\
    source_openPisAtFvars(source_ctxNumParams ctx)(cv_type cv)0=SOME(opened,tail) /\
    source_stripPis(source_ctxNumParams ctx)(cv_type cv)=SOME(fs,source_mkPis(source_contextIndices ctx m)(ESort s)) /\
    source_gradedTy S cval env phi base(cv_type cv) /\ source_spineFit S cval env phi base fs values /\
    Level_eval phi s=Level_eval phi(source_ctxSort ctx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxNumParams ctx=source_bs_nP p /\ source_ctxNames ctx=source_memberNames p1 /\
    source_ctxFind ctx=Env_find out /\ source_ctxSort ctx=source_bs_resSort p1` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_LAYOUT];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(cv:constant_val)cvs` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMER_LOOKUP];ALL_TAC] THEN
  SUBGOAL_THEN `?ms. MEM ms(source_bs_members p) /\
    source_checkBlockTele r env(source_bs_nP p)ms=INR(cv,source_formerSort cv) /\
    !phi. Level_eval phi(source_formerSort cv)=Level_eval phi(source_bs_resSort p1)`
   (X_CHOOSE_THEN `ms:source_member_shape` STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_MEMBER_SORT];ALL_TAC] THEN
  SUBGOAL_THEN `?opened tail. source_openPisAtFvars(source_bs_nP p)(cv_type cv)0=SOME(opened,tail)`
   (X_CHOOSE_THEN `opened:kexpr list`(X_CHOOSE_THEN `tail:kexpr` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_STORED_FORMER_OPEN];ALL_TAC] THEN
  SUBGOAL_THEN `source_contextIndices ctx m=source_formerIndices(source_bs_nP p)cv` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTEXT_FORMER_FOUND];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`opened:kexpr list`;`tail:kexpr`;`source_formerParameters(source_bs_nP p)cv`;`source_formerSort cv`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_FORMER_SCOPE];
    ASM_MESON_TAC[SOURCE_BLOCK_FORMER_SCOPE];
    ASM_MESON_TAC[SOURCE_STORED_FORMER_PARAMETERS];
    ASM_MESON_TAC[SOURCE_BLOCK_FORMER_TYPE];
    ASM_MESON_TAC[SOURCE_ACCEPTED_STORED_PARAMETER_FIT]]);;
let SOURCE_ACCEPTED_CANDIDATE_CONTEXT = prove
 (`!S cval env phi r p isRec out cvs p1 first ctx hs base values iws X.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\
   source_nthOption cvs 0=SOME first /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_spineFit S cval env phi base(source_formerParameters(source_bs_nP p)first)values /\
   c_inTupleSpace(st_core S)(Level_eval phi(source_ctxSort ctx))(LENGTH(source_ctxNames ctx))
    (\j. source_fieldTower S cval env phi(source_consValues values base)(iws j)(source_contextIndices ctx j))X ==>
   GSat S cval env(source_variableContext(APPEND(source_ctxParams ctx)hs))phi
    (source_consValues(source_memberHoles S cval env phi(source_consValues values base)
      (LENGTH(source_ctxNames ctx))(source_contextIndices ctx)iws X)(source_consValues values base))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_boundVariables(source_ctxParams ctx) /\
    GSat S cval env(source_variableContext(source_ctxParams ctx))phi(source_consValues values base)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_PARAMETER_CONTEXT];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_MEMBER_CONTEXT_GSAT THEN EXISTS_TAC `Level_eval phi(source_ctxSort ctx)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN];
    MAP_EVERY X_GEN_TAC[`m:num`;`cv:constant_val`;`caps:ind_caps`] THEN STRIP_TAC THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
     `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`first:constant_val`;
     `ctx:source_nest_ctx`;`hs:kexpr list`;`base:num->V`;`values:V list`;`m:num`;`cv:constant_val`;`caps:ind_caps`]
     SOURCE_ACCEPTED_CONTEXT_FIELDS) THEN ASM_REWRITE_TAC[]]);;
let source_accepted_candidate_theorems = [
 "SOURCE_CONTEXT_FORMER_FOUND",SOURCE_CONTEXT_FORMER_FOUND;
 "SOURCE_ACCEPTED_CONTEXT_LAYOUT",SOURCE_ACCEPTED_CONTEXT_LAYOUT;
 "SOURCE_ACCEPTED_CONTEXT_FIELDS",SOURCE_ACCEPTED_CONTEXT_FIELDS;
 "SOURCE_ACCEPTED_CANDIDATE_CONTEXT",SOURCE_ACCEPTED_CANDIDATE_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ACCEPTED CANDIDATE VERIFIED] %s\n%!" name)source_accepted_candidate_theorems;;
