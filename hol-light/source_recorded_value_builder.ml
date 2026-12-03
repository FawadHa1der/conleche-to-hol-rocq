(* Actual return-value support suffices to grade the projected fields of
   the recorded singleton constructor; unused annotation-name support is
   not required. *)
open Con_leche;;
open Spine_model;;
open Source_context;;
open Source_field_checked;;
open Source_hole_values;;
open Source_resolution_fields;;
open Source_ctor_value_type;;
open Source_single_fibre_builder;;
open Source_fitted_telescope_slots;;
let SOURCE_RECORDED_SINGLE_VALUE_BUILDER = prove
 (`!S cval env next out phi ctx rho values iws p outs m n body ty fs iw idx major.
   let frame=source_recordedCarrierFrame S cval env phi ctx rho values iws p outs in
   let fields=MAP(\i. st_field S(SUC i)major)(source_indices(LENGTH fs)) in
   let ctor=source_holeFamily S cval env phi frame fs
     (\xs. source_injection S(Level_eval phi(source_ctxSort ctx))0 xs) in
   SetTheory S /\ source_retainedNames cval env next out /\ source_ctxNames ctx=source_memberNames p /\
   ALL2(ALL2(source_ctorRecordClosed(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0)))
    (MAP source_ms_ctors(source_bs_members p))outs /\
   (!m j fs. m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p outs m)j=SOME fs /\
     ~(Level_eval phi(source_ctxSort ctx)=0) ==>
     source_fieldBounds S cval env phi frame(Level_eval phi(source_ctxSort ctx))fs) /\
   m<LENGTH(source_ctxNames ctx) /\ source_recordedFields ctx p outs m=[fs] /\
   source_getDefault(source_recordedResults ctx p outs m)0[]=MAP(source_readAt(source_hiAt ctx 0+n))(getAppArgs body) /\
   source_nestResHead body /\ ALL(source_valueResolved env)(MAP(source_readAt(source_hiAt ctx 0+n))(getAppArgs body)) /\
   getAppFn body=EFVar(source_ctxNumParams ctx+m)ty /\ LENGTH fs=n /\
   LENGTH(getAppArgs body)=LENGTH(source_contextIndices ctx m) /\ ALL(source_constsResolve env)fs /\
   source_gradedTy S next out phi frame(source_mkPis fs(source_readAt(source_hiAt ctx 0+n)body)) /\
   st_mem S major(source_blockFibre S cval env phi(Level_eval phi(source_ctxSort ctx))iw frame
     [fs](source_recordedResults ctx p outs m)idx) /\ ~(major=st_pt S) ==>
   spine_slots S ctor fields /\ spine_apps S ctor fields=major`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_spineFit S cval env phi
    (source_recordedCarrierFrame S cval env phi ctx rho values iws p outs)fs
    (MAP(\i. st_field S(SUC i)major)(source_indices(LENGTH fs))) /\
    source_injection S(Level_eval phi(source_ctxSort ctx))0
    (MAP(\i. st_field S(SUC i)major)(source_indices(LENGTH fs)))=major` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_SINGLE_FIBRE_FIELD_BUILDER THEN
    MAP_EVERY EXISTS_TAC[`iw:num`;`source_recordedResults ctx p outs m`;`idx:V`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`next:kname->(kname->num)->V`;
    `out:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;`rho:num->V`;`values:V list`;
    `iws:(kname->num)->num->num`;`p:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;
    `m:num`;`n:num`;`body:kexpr`;`ty:kexpr`;`0`;`fs:kexpr list`]SOURCE_RECORDED_CONSTRUCTOR_VALUE_TYPE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS];DISCH_TAC] THEN
  SUBGOAL_THEN `source_spineFit S next out phi
    (source_recordedCarrierFrame S cval env phi ctx rho values iws p outs)fs
    (MAP(\i. st_field S(SUC i)major)(source_indices(LENGTH fs)))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`fs:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
      `next:kname->(kname->num)->V`;`out:kenv`;`phi:kname->num`;
      `source_recordedCarrierFrame S cval env phi ctx rho values iws p outs`;
      `MAP(\i. st_field S(SUC i)major)(source_indices(LENGTH(fs:kexpr list)))`]
      SOURCE_RESOLVED_SPINE_FIT) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `GradedDenoted S next out(source_mkPis fs(source_readAt(source_hiAt ctx 0+n)body))phi
    (source_recordedCarrierFrame S cval env phi ctx rho values iws p outs)` ASSUME_TAC THENL
   [UNDISCH_TAC `source_gradedTy S next out phi
      (source_recordedCarrierFrame S cval env phi ctx rho values iws p outs)
      (source_mkPis fs(source_readAt(source_hiAt ctx 0+n)body))` THEN
    SIMP_TAC[SOURCE_GRADEDTY];ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`next:kname->(kname->num)->V`;`out:kenv`;`phi:kname->num`;
      `source_recordedCarrierFrame S cval env phi ctx rho values iws p outs`;`fs:kexpr list`;
      `MAP(\i. st_field S(SUC i)major)(source_indices(LENGTH(fs:kexpr list)))`;
      `source_readAt(source_hiAt ctx 0+n)body`;
      `source_holeFamily S cval env phi(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs)fs
        (\xs. source_injection S(Level_eval phi(source_ctxSort ctx))0 xs)`]SOURCE_FITTED_TELESCOPE_SLOTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ASM_SIMP_TAC[SOURCE_HOLE_FAMILY_APP]]);;
let source_recorded_value_builder_theorems=[
 "SOURCE_RECORDED_SINGLE_VALUE_BUILDER",SOURCE_RECORDED_SINGLE_VALUE_BUILDER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORDED VALUE BUILDER VERIFIED] %s\n%!" name)source_recorded_value_builder_theorems;;
