(* The constructor heads used by the source checker read the concrete value
   selected from its finite records, at the actual declared universe list. *)
open Con_leche;;
open Source_ctor_installed_values;;
let SOURCE_INSTALLED_CTOR_HEAD = prove
 (`!S cval env next out ctx iws p outs cv nf phi us.
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\ MEM(cv,nf)(source_allCtors p) ==>
   source_projectionHead S(source_recordedCtorReadings S cval env next out ctx iws p outs)
    (source_consSumCtors(source_bs_nP p)(source_allCtors p)out)phi(cv_name cv)us=
   source_recordedCtorValue S cval env next out ctx iws p outs cv(Level_substFn phi(cv_lparams cv)us)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Env_find(source_consSumCtors(source_bs_nP p)(source_allCtors p)out)(cv_name cv)=
    SOME(CICtor cv(source_bs_nP p)nf)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CTORS_LOOKUP_MEMBER THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_PROJECTION_HEAD] THEN
  MP_TAC(SPECL[`S:st_ops`;`source_recordedCtorReadings S cval env next out ctx iws p outs`;
    `source_consSumCtors(source_bs_nP p)(source_allCtors p)out`;`phi:kname->num`;`\i:num. st_pt S`;
    `cv_name cv`;`us:klevel list`;`CICtor cv(source_bs_nP p)nf`]INTERP_ECONST_SOME) THEN
  ASM_REWRITE_TAC[toConstantVal] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SOURCE_RECORDED_CTOR_READINGS_MEMBER THEN EXISTS_TAC `nf:num` THEN ASM_REWRITE_TAC[]);;
let SOURCE_INSTALLED_CTOR_SELECTED_HEAD = prove
 (`!S cval env next out ctx iws p outs cv nf phi us m j n closed.
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\ MEM(cv,nf)(source_allCtors p) /\
   source_find(\e:constant_val#num#num#num#kexpr. FST e=cv)(source_recordedCtorEntries p outs)=SOME(cv,m,j,n,closed) ==>
   source_projectionHead S(source_recordedCtorReadings S cval env next out ctx iws p outs)
    (source_consSumCtors(source_bs_nP p)(source_allCtors p)out)phi(cv_name cv)us=
   source_namedRecordedCtor S cval env next out ctx iws p outs cv n j closed(Level_substFn phi(cv_lparams cv)us)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`next:kname->(kname->num)->V`;`out:kenv`;
    `ctx:source_nest_ctx`;`iws:(kname->num)->num->num`;`p:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;
    `cv:constant_val`;`nf:num`;`phi:kname->num`;`us:klevel list`]SOURCE_INSTALLED_CTOR_HEAD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SOURCE_RECORDED_CTOR_VALUE_RUN THEN EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[]);;
let source_ctor_installed_heads_theorems=[
 "SOURCE_INSTALLED_CTOR_HEAD",SOURCE_INSTALLED_CTOR_HEAD;
 "SOURCE_INSTALLED_CTOR_SELECTED_HEAD",SOURCE_INSTALLED_CTOR_SELECTED_HEAD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR INSTALLED HEADS VERIFIED] %s\n%!" name)source_ctor_installed_heads_theorems;;
