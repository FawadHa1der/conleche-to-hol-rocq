(* The constructed named value computes on every fitting payload,
   including erased proofs; no nonpoint or runtime slot test is required. *)
open Con_leche;;
open Source_ctor_universe_values;;
open Source_ctor_installed_heads;;
let SOURCE_NAMED_CTOR_FIT_APPLICATION = prove
 (`!S cval env next out ctx iws p outs cv nf j closed phi us values xs.
   SetTheory S /\
   source_spineFit S next out(Level_substFn phi(cv_lparams cv)us)(\i. st_empty S)
    (source_formerParameters(source_ctxNumParams ctx)cv)values /\
   source_spineFit S cval env(Level_substFn phi(cv_lparams cv)us)
    (source_recordedCarrierFrame S cval env(Level_substFn phi(cv_lparams cv)us)ctx(\i. st_empty S)values iws p outs)
    (source_readCtorFields(source_hiAt ctx 0)nf closed)xs ==>
   spine_apps S(source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed(Level_substFn phi(cv_lparams cv)us))(APPEND values xs)=
    source_injection S(Level_eval(Level_substFn phi(cv_lparams cv)us)(source_ctxSort ctx))j xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_INSTANTIATED_NAMED_CTOR;SPINE_APPS_APPEND] THEN
  ASM_SIMP_TAC[SOURCE_HOLE_FAMILY_APP] THEN
  MATCH_MP_TAC SOURCE_RECORDED_CTOR_AT_APP THEN ASM_REWRITE_TAC[]);;
let SOURCE_INSTALLED_CTOR_FIT_APPLICATION = prove
 (`!S cval env next out ctx iws p outs cv nf j m closed phi us values xs.
   SetTheory S /\ source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\ MEM(cv,nf)(source_allCtors p) /\
   source_find(\e:constant_val#num#num#num#kexpr. FST e=cv)(source_recordedCtorEntries p outs)=SOME(cv,m,j,nf,closed) /\
   source_spineFit S next out(Level_substFn phi(cv_lparams cv)us)(\i. st_empty S)
    (source_formerParameters(source_ctxNumParams ctx)cv)values /\
   source_spineFit S cval env(Level_substFn phi(cv_lparams cv)us)
    (source_recordedCarrierFrame S cval env(Level_substFn phi(cv_lparams cv)us)ctx(\i. st_empty S)values iws p outs)
    (source_readCtorFields(source_hiAt ctx 0)nf closed)xs ==>
   spine_apps S(source_projectionHead S(source_recordedCtorReadings S cval env next out ctx iws p outs)
    (source_consSumCtors(source_bs_nP p)(source_allCtors p)out)phi(cv_name cv)us)(APPEND values xs)=
    source_injection S(Level_eval(Level_substFn phi(cv_lparams cv)us)(source_ctxSort ctx))j xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`next:kname->(kname->num)->V`;`out:kenv`;
    `ctx:source_nest_ctx`;`iws:(kname->num)->num->num`;`p:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;
    `cv:constant_val`;`nf:num`;`phi:kname->num`;`us:klevel list`;`m:num`;`j:num`;`nf:num`;`closed:kexpr`]SOURCE_INSTALLED_CTOR_SELECTED_HEAD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SOURCE_NAMED_CTOR_FIT_APPLICATION THEN ASM_REWRITE_TAC[]);;
let source_constructor_application_theorems=[
 "SOURCE_NAMED_CTOR_FIT_APPLICATION",SOURCE_NAMED_CTOR_FIT_APPLICATION;
 "SOURCE_INSTALLED_CTOR_FIT_APPLICATION",SOURCE_INSTALLED_CTOR_FIT_APPLICATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CONSTRUCTOR APPLICATION VERIFIED] %s\n%!" name)source_constructor_application_theorems;;
