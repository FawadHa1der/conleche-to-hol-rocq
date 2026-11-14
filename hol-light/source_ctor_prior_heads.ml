(* Both actual installation stages retain prior named readings at every
   universe instance, with no global universe-support assumption. *)
open Con_leche;;
open Source_ctor_former_heads;;
let SOURCE_ACCEPTED_PRIOR_FORMER_HEAD = prove
 (`!S cval env r p isRec out cvs p1 ctx iws outs n ci phi us.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ Env_find env n=SOME ci ==>
   source_projectionHead S(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out phi n us=
   source_projectionHead S cval env phi n us`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;`p:source_block_shape`;`isRec:bool`;
    `out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`iws:(kname->num)->num->num`;
    `source_recordedFields ctx p1 outs`;
    `source_recordedResults ctx p1 outs`;`n:kname`;`ci:constant_info`]
    SOURCE_ACCEPTED_FORMERS_OLD) THEN
  ASM_REWRITE_TAC[SOURCE_RECORDED_FIELDS;SOURCE_RECORDED_RESULTS] THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_PROJECTION_HEAD;interp] THEN ASM_SIMP_TAC[]);;
let SOURCE_ACCEPTED_PRIOR_INSTALLED_HEAD = prove
 (`!S cval env r p isRec out cvs p1 ctx cr css sorts iws outs n ci phi us.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\ Env_find env n=SOME ci ==>
   source_projectionHead S
    (source_recordedCtorReadings S cval env(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out ctx iws p1 outs)
    (source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out)phi n us=
   source_projectionHead S cval env phi n us`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_formersFresh out(MAP FST(source_allCtors p1))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_CTOR_LIST_FRESH THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`;
      `cr:source_calls`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find out n=SOME ci` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_LOOKUP_GROWTH;SOURCE_LOOKUP_GROWTH];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`source_recordedFormerReadings S cval env ctx iws p1 outs cvs`;
    `out:kenv`;`ctx:source_nest_ctx`;`iws:(kname->num)->num->num`;`p1:source_block_shape`;
    `outs:((source_nest_kind list#kexpr)list)list`;`n:kname`;`ci:constant_info`;
    `phi:kname->num`;`us:klevel list`]SOURCE_CTOR_RETAINED_HEAD) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SOURCE_ACCEPTED_PRIOR_FORMER_HEAD THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`ci:constant_info`] THEN ASM_REWRITE_TAC[]);;
let source_ctor_prior_heads_theorems=[
 "SOURCE_ACCEPTED_PRIOR_FORMER_HEAD",SOURCE_ACCEPTED_PRIOR_FORMER_HEAD;
 "SOURCE_ACCEPTED_PRIOR_INSTALLED_HEAD",SOURCE_ACCEPTED_PRIOR_INSTALLED_HEAD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR PRIOR HEADS VERIFIED] %s\n%!" name)source_ctor_prior_heads_theorems;;
