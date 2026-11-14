(* Constructor installation retains each accepted former head. Arbitrary
   universe instantiations read the same concrete family assignment. *)
open Con_leche;;
open Source_ctor_native_install;;
open Source_ctor_installed_values;;
let SOURCE_CTOR_RETAINED_HEAD = prove
 (`!S cval env next out ctx iws p outs n ci phi us.
   source_formersFresh out(MAP FST(source_allCtors p)) /\ Env_find out n=SOME ci ==>
   source_projectionHead S(source_recordedCtorReadings S cval env next out ctx iws p outs)
    (source_consSumCtors(source_bs_nP p)(source_allCtors p)out)phi n us=
   source_projectionHead S next out phi n us`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Env_find(source_consSumCtors(source_bs_nP p)(source_allCtors p)out)n=SOME ci` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTORS_LOOKUP_GROWTH;SOURCE_LOOKUP_GROWTH];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_PROJECTION_HEAD] THEN
  MP_TAC(SPECL[`S:st_ops`;`source_recordedCtorReadings S cval env next out ctx iws p outs`;
    `source_consSumCtors(source_bs_nP p)(source_allCtors p)out`;`phi:kname->num`;`\i:num. st_pt S`;`n:kname`;`us:klevel list`;`ci:constant_info`]
    INTERP_ECONST_SOME) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`next:kname->(kname->num)->V`;`out:kenv`;`phi:kname->num`;`\i:num. st_pt S`;`n:kname`;`us:klevel list`;`ci:constant_info`]
    INTERP_ECONST_SOME) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SOURCE_RECORDED_CTOR_READINGS_OLD THEN EXISTS_TAC `ci:constant_info` THEN ASM_REWRITE_TAC[]);;
let SOURCE_ACCEPTED_FORMER_HEAD = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws fields results m cv phi us.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ source_nthOption cvs m=SOME cv ==>
   source_projectionHead S(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out phi(cv_name cv)us=
    source_namedFormer S cval env ctx cv iws fields results m(Level_substFn phi(cv_lparams cv)us)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;`p:source_block_shape`;
    `isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `iws:(kname->num)->num->num`;`fields:num->(kexpr list)list`;`results:num->(kexpr list)list`;`m:num`;`cv:constant_val`]
    SOURCE_ACCEPTED_FORMER_VALUE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_PROJECTION_HEAD] THEN
  MP_TAC(SPECL[`S:st_ops`;`source_acceptedFormerReadings S cval env ctx iws fields results cvs`;`out:kenv`;`phi:kname->num`;
    `\i:num. st_pt S`;`cv_name cv`;`us:klevel list`;`CIIndAll cv(source_blockCapsAt p1 m isRec)`]INTERP_ECONST_SOME) THEN
  ASM_REWRITE_TAC[toConstantVal] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;
let SOURCE_RECORDED_FORMER_HEAD = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws outs m cv phi us.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ source_nthOption cvs m=SOME cv ==>
   source_projectionHead S(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out phi(cv_name cv)us=
    source_namedFormer S cval env ctx cv iws(source_recordedFields ctx p1 outs)(source_recordedResults ctx p1 outs)m
      (Level_substFn phi(cv_lparams cv)us)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS;SOURCE_RECORDED_FIELDS;SOURCE_RECORDED_RESULTS] THEN
  MATCH_MP_TAC SOURCE_ACCEPTED_FORMER_HEAD THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`p1:source_block_shape`;`hs:kexpr list`] THEN ASM_REWRITE_TAC[]);;
let source_ctor_former_heads_theorems=[
 "SOURCE_CTOR_RETAINED_HEAD",SOURCE_CTOR_RETAINED_HEAD;
 "SOURCE_ACCEPTED_FORMER_HEAD",SOURCE_ACCEPTED_FORMER_HEAD;
 "SOURCE_RECORDED_FORMER_HEAD",SOURCE_RECORDED_FORMER_HEAD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR FORMER HEADS VERIFIED] %s\n%!" name)source_ctor_former_heads_theorems;;
