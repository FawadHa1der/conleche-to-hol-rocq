(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_contextual_ctor_value;;
open Source_anyfuel_prefix;;
open Source_constructor_reading_parts;;
open Source_contextual_ctor_value;;
open Source_contextual_single_builder;;
open Source_crest_parameters;;
open Source_ctor_eta_shape;;
open Source_hole_telescope;;
open Source_nest_records;;
open Source_recorded_ctor_assignment;;
open Source_recorded_row_exact;;
open Source_recorded_value_builder;;

let SOURCE_ANYFUEL_CONTEXTUAL_SINGLE_CTOR_BUILDER = prove
 (`!S cval env next out phi ctx rho values iws p allouts r fuel hs cv nf cs st ks closed os st' c m j q p0 isRec cvs mode anyFuel iw idx major.
   source_storedResolved env env /\ source_checkBlockInds q env p0 isRec=INR(out,cvs,p) /\
   source_checkConstantVal(source_pureKnot mode anyFuel)out cv=INR T /\
   SetTheory S /\ source_retainedNames cval env next out /\ source_callsSound S next out phi r /\
   source_ctxNames ctx=source_memberNames p /\ LENGTH hs=LENGTH(source_ctxNames ctx) /\
   LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx /\
   source_boundVariables(APPEND(source_ctxParams ctx)hs) /\
   GSat S next out(source_variableContext(APPEND(source_ctxParams ctx)hs))phi
    (source_recordedCarrierFrame S cval env phi ctx rho values iws p allouts) /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\ cv_lparams cv=source_ctxLps ctx /\
   source_ctorReturnChecked out c(source_ctxLps ctx)(source_ctxNumParams ctx)(LENGTH(source_contextIndices ctx m))cv nf /\
   source_findIndex c(source_ctxNames ctx)=SOME m /\
   source_nestCtors ctx r out(\crest. source_nestPos r out ctx(fuel crest))[]
    (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)hs(CONS(cv,nf)cs)st=
    INR(CONS(ks,closed)os,st') /\
   source_nthOption(source_ms_ctors(source_blockMemberAt p m))j=SOME(cv,nf) /\
   source_nthOption(source_getDefault allouts m[])j=SOME(ks,closed) /\
   ALL(source_constsResolve env)(source_readCtorFields(source_hiAt ctx 0)nf closed) /\
   ALL2(ALL2(source_ctorRecordClosed(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0)))
    (MAP source_ms_ctors(source_bs_members p))allouts /\
   (!m j fs. m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p allouts m)j=SOME fs /\
     ~(Level_eval phi(source_ctxSort ctx)=0) ==>
     source_fieldBounds S cval env phi(source_recordedCarrierFrame S cval env phi ctx rho values iws p allouts)
      (Level_eval phi(source_ctxSort ctx))fs) /\
   source_recordedFields ctx p allouts m=[source_readCtorFields(source_hiAt ctx 0)nf closed] /\
   st_mem S major(source_blockFibre S cval env phi(Level_eval phi(source_ctxSort ctx))iw
     (source_recordedCarrierFrame S cval env phi ctx rho values iws p allouts)
     [source_readCtorFields(source_hiAt ctx 0)nf closed](source_recordedResults ctx p allouts m)idx) /\
   ~(major=st_pt S) ==>
   spine_slots S(source_recordedCtorAt S cval env phi ctx rho values iws p allouts j nf closed)
    (MAP(\i. st_field S(SUC i)major)(source_indices nf)) /\
   spine_apps S(source_recordedCtorAt S cval env phi ctx rho values iws p allouts j nf closed)
    (MAP(\i. st_field S(SUC i)major)(source_indices nf))=major`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `m<LENGTH(source_ctxNames ctx)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FIND_INDEX_BOUND];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`next:kname->(kname->num)->V`;`phi:kname->num`;`ctx:source_nest_ctx`;`r:source_calls`;
    `out:kenv`;`fuel:kexpr->num`;`[]:source_nest_hole list`;`source_hiAt ctx 0`;`source_ctxParams ctx`;
    `source_ctxNames ctx`;`hs:kexpr list`;`cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;`st:source_nest_state`;
    `ks:source_nest_kind list`;`closed:kexpr`;`os:(source_nest_kind list#kexpr)list`;`st':source_nest_state`;
    `source_recordedCarrierFrame S cval env phi ctx rho values iws p allouts`;`c:kname`;
    `source_ctxLps ctx`;`source_ctxNumParams ctx`;`LENGTH(source_contextIndices ctx m)`;`m:num`;`q:source_calls`;`env:kenv`;`p0:source_block_shape`;
    `isRec:bool`;`cvs:constant_val list`;`p:source_block_shape`;`mode:source_mode`;`anyFuel:num`]
      SOURCE_ANYFUEL_CONTEXTUAL_CTOR_VALUE_READING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LENGTH_APPEND;SOURCE_HI_AT;ADD_CLAUSES];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `nds:kexpr list`
   (X_CHOOSE_THEN `body:kexpr`(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_readCtorFields(source_hiAt ctx 0)nf closed=source_readFields(source_hiAt ctx 0)nds` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_READ_CTOR_EXACT;SOURCE_READ_FIELDS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_recordedFields ctx p allouts m)j=SOME(source_readFields(source_hiAt ctx 0)nds) /\
    source_getDefault(source_recordedResults ctx p allouts m)j[]=MAP(source_readAt(source_hiAt ctx 0+nf))(getAppArgs body)`
    STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RECORDED_ROW_EXACT THEN MAP_EVERY EXISTS_TAC[`cv:constant_val`;`ks:source_nest_kind list`;`closed:kexpr`] THEN
    ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `j=0` SUBST_ALL_TAC THENL
   [MP_TAC(SPECL[`j:num`;`source_readCtorFields(source_hiAt ctx 0)nf closed`;
      `source_readFields(source_hiAt ctx 0)nds`]SOURCE_SINGLE_FIELD_INDEX) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[];MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `source_gradedTy S next out phi
    (source_recordedCarrierFrame S cval env phi ctx rho values iws p allouts)
    (source_mkPis(source_readFields(source_hiAt ctx 0)nds)(source_readAt(source_hiAt ctx 0+nf)body))` ASSUME_TAC THENL
   [UNDISCH_TAC `source_gradedTy S next out phi
      (source_recordedCarrierFrame S cval env phi ctx rho values iws p allouts)(source_readAt(source_hiAt ctx 0)closed)` THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `next:kname->(kname->num)->V`;`out:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;
    `rho:num->V`;`values:V list`;`iws:(kname->num)->num->num`;`p:source_block_shape`;
    `allouts:((source_nest_kind list#kexpr)list)list`;`m:num`;`nf:num`;`body:kexpr`;`ty:kexpr`;
    `source_readFields(source_hiAt ctx 0)nds`;`iw:num`;`idx:V`;`major:V`]
    SOURCE_RECORDED_SINGLE_VALUE_BUILDER) THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH] THEN
    REWRITE_TAC[GSYM(ASSUME `source_readCtorFields(source_hiAt ctx 0)nf closed=source_readFields(source_hiAt ctx 0)nds`)] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[SOURCE_RECORDED_CTOR_AT] THEN ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH]]);;
let source_anyfuel_contextual_single_builder_theorems=[
 "SOURCE_ANYFUEL_CONTEXTUAL_SINGLE_CTOR_BUILDER",SOURCE_ANYFUEL_CONTEXTUAL_SINGLE_CTOR_BUILDER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_contextual_single_builder_theorems;;
