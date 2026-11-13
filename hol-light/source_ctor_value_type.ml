(* The original normalized carrier and field family use the actual executable
   return-value support, without requiring unused projection-name support. *)
open Con_leche;;
open Source_return_value_support;;
open Source_recorded_ctor_type;;
let SOURCE_TYPED_MEMBER_RETURN_VALUE_PRIOR = prove
 (`!S cval env next out phi params np k ids iws X n body m ty xs s.
   SetTheory S /\ source_retainedNames cval env next out /\ source_nestResHead body /\
   ALL(source_valueResolved env)(MAP(source_readAt((np+k)+n))(getAppArgs body)) /\ m<k /\ getAppFn body=EFVar(np+m)ty /\ LENGTH xs=n /\
   LENGTH(getAppArgs body)=LENGTH((ids:num->kexpr list)m) /\
   c_inTupleSpace(st_core S)(Level_eval phi s)k
     (\j. source_fieldTower S cval env phi params(iws j)(ids j))X /\
   source_gradedTy S next out phi
     (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X))
     (source_readAt((np+k)+n)body) ==>
   st_mem S(source_indexValue S cval env phi(iws m)
     (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X))
     (MAP(source_readAt((np+k)+n))(getAppArgs body)))
     (source_fieldTower S cval env phi params(iws m)(ids m)) /\
   interp S next out(source_readAt((np+k)+n)body)phi
     (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X))=
    st_app S(X m)(source_indexValue S cval env phi(iws m)
      (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X))
      (MAP(source_readAt((np+k)+n))(getAppArgs body)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SOURCE_TYPED_MEMBER_RETURN) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_indexValue S next out phi(iws m)
    (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X))
    (MAP(source_readAt((np+k)+n))(getAppArgs body))=
   source_indexValue S cval env phi(iws m)
    (source_consValues xs(source_pushedCtorFrame(source_memberHoles S cval env phi params k ids iws)params X))
    (MAP(source_readAt((np+k)+n))(getAppArgs body))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_VALUE_INDEX_RETAINED THEN ASM_REWRITE_TAC[];ASM_REWRITE_TAC[]]);;
let SOURCE_RECORDED_RETURN_VALUE_PRIOR = prove
 (`!S cval env next out phi ctx rho values iws p outs m n body ty xs.
   SetTheory S /\ source_retainedNames cval env next out /\ source_nestResHead body /\
   ALL(source_valueResolved env)(MAP(source_readAt(source_hiAt ctx 0+n))(getAppArgs body)) /\ m<LENGTH(source_ctxNames ctx) /\
   getAppFn body=EFVar(source_ctxNumParams ctx+m)ty /\ LENGTH xs=n /\
   LENGTH(getAppArgs body)=LENGTH(source_contextIndices ctx m) /\
   source_gradedTy S next out phi
    (source_consValues xs(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs))
    (source_readAt(source_hiAt ctx 0+n)body) ==>
   st_mem S(source_recordedReturnIndex S cval env phi ctx rho values iws p outs m n body xs)
    (source_acceptedIndexSpace S cval env phi ctx rho values(iws phi)m) /\
   interp S next out(source_readAt(source_hiAt ctx 0+n)body)phi
    (source_consValues xs(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs))=
   st_app S(source_acceptedCarrier S cval env phi ctx rho values(iws phi)
    (source_recordedFields ctx p outs)(source_recordedResults ctx p outs)m)
    (source_recordedReturnIndex S cval env phi ctx rho values iws p outs m n body xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`next:kname->(kname->num)->V`;`out:kenv`;
    `phi:kname->num`;`source_consValues values rho`;`source_ctxNumParams ctx`;`LENGTH(source_ctxNames ctx)`;
    `source_contextIndices ctx`;`(iws:(kname->num)->num->num)phi`;
    `source_acceptedCarrier S cval env phi ctx rho values(iws phi)(source_recordedFields ctx p outs)(source_recordedResults ctx p outs)`;
    `n:num`;`body:kexpr`;`m:num`;`ty:kexpr`;`xs:V list`;`source_ctxSort ctx`]SOURCE_TYPED_MEMBER_RETURN_VALUE_PRIOR) THEN
  REWRITE_TAC[SOURCE_PUSHED_CTOR_FRAME] THEN
  ONCE_REWRITE_TAC[GSYM SOURCE_ACCEPTED_FRAME] THEN
  REWRITE_TAC[GSYM SOURCE_RECORDED_CARRIER_FRAME_EXACT] THEN
  SUBGOAL_THEN `source_ctxNumParams ctx+LENGTH(source_ctxNames ctx)=source_hiAt ctx 0` SUBST1_TAC THENL
   [REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES];ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM SOURCE_ACCEPTED_INDEX_SPACE;GSYM SOURCE_RECORDED_RETURN_INDEX] THEN
  REWRITE_TAC[SOURCE_ACCEPTED_INDEX_SPACE;ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[SOURCE_ACCEPTED_INDEX_SPACE]SOURCE_ACCEPTED_CARRIER_TYPED) THEN ASM_REWRITE_TAC[]);;
let SOURCE_RECORDED_CONSTRUCTOR_VALUE_BODY = prove
 (`!S cval env next out phi ctx rho values iws p outs m n body ty j fs xs.
   SetTheory S /\ source_retainedNames cval env next out /\ source_ctxNames ctx=source_memberNames p /\
   ALL2(ALL2(source_ctorRecordClosed(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0)))
    (MAP source_ms_ctors(source_bs_members p))outs /\
   (!m j fs. m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p outs m)j=SOME fs /\
     ~(Level_eval phi(source_ctxSort ctx)=0) ==>
     source_fieldBounds S cval env phi(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs)
      (Level_eval phi(source_ctxSort ctx))fs) /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p outs m)j=SOME fs /\
   source_getDefault(source_recordedResults ctx p outs m)j[]=MAP(source_readAt(source_hiAt ctx 0+n))(getAppArgs body) /\
   source_nestResHead body /\ ALL(source_valueResolved env)(MAP(source_readAt(source_hiAt ctx 0+n))(getAppArgs body)) /\
   getAppFn body=EFVar(source_ctxNumParams ctx+m)ty /\ LENGTH xs=n /\
   LENGTH(getAppArgs body)=LENGTH(source_contextIndices ctx m) /\
   source_spineFit S cval env phi(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs)fs xs /\
   source_gradedTy S next out phi
    (source_consValues xs(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs))
    (source_readAt(source_hiAt ctx 0+n)body) ==>
   st_mem S(source_injection S(Level_eval phi(source_ctxSort ctx))j xs)
    (interp S next out(source_readAt(source_hiAt ctx 0+n)body)phi
     (source_consValues xs(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`next:kname->(kname->num)->V`;`out:kenv`;
   `phi:kname->num`;`ctx:source_nest_ctx`;`rho:num->V`;`values:V list`;`iws:(kname->num)->num->num`;`p:source_block_shape`;
   `outs:((source_nest_kind list#kexpr)list)list`;`m:num`;`n:num`;`body:kexpr`;`ty:kexpr`;`xs:V list`]SOURCE_RECORDED_RETURN_VALUE_PRIOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_RECORDED_CONSTRUCTOR_MEMBER THEN EXISTS_TAC `fs:kexpr list` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOURCE_CTOR_FITS_AT;GSYM SOURCE_RECORDED_CARRIER_FRAME_EXACT] THEN
  ASM_REWRITE_TAC[SOURCE_RECORDED_RETURN_INDEX]);;
let SOURCE_RECORDED_CONSTRUCTOR_VALUE_TYPE = prove
 (`!S cval env next out phi ctx rho values iws p outs m n body ty j fs.
   SetTheory S /\ source_retainedNames cval env next out /\ source_ctxNames ctx=source_memberNames p /\
   ALL2(ALL2(source_ctorRecordClosed(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0)))
    (MAP source_ms_ctors(source_bs_members p))outs /\
   (!m j fs. m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p outs m)j=SOME fs /\
     ~(Level_eval phi(source_ctxSort ctx)=0) ==>
     source_fieldBounds S cval env phi(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs)
      (Level_eval phi(source_ctxSort ctx))fs) /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p outs m)j=SOME fs /\
   source_getDefault(source_recordedResults ctx p outs m)j[]=MAP(source_readAt(source_hiAt ctx 0+n))(getAppArgs body) /\
   source_nestResHead body /\ ALL(source_valueResolved env)(MAP(source_readAt(source_hiAt ctx 0+n))(getAppArgs body)) /\
   getAppFn body=EFVar(source_ctxNumParams ctx+m)ty /\ LENGTH fs=n /\
   LENGTH(getAppArgs body)=LENGTH(source_contextIndices ctx m) /\ ALL(source_constsResolve env)fs /\
   source_gradedTy S next out phi(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs)
    (source_mkPis fs(source_readAt(source_hiAt ctx 0+n)body)) ==>
   st_mem S(source_holeFamily S cval env phi
     (source_recordedCarrierFrame S cval env phi ctx rho values iws p outs)fs
     (\xs. source_injection S(Level_eval phi(source_ctxSort ctx))j xs))
    (interp S next out(source_mkPis fs(source_readAt(source_hiAt ctx 0+n)body))phi
     (source_recordedCarrierFrame S cval env phi ctx rho values iws p outs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_RETAINED_HOLE_FAMILY_TYPE_MEMBER THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_GRADEDTY];ALL_TAC] THEN
  X_GEN_TAC `xs:V list` THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_RECORDED_CONSTRUCTOR_VALUE_BODY THEN
  MAP_EVERY EXISTS_TAC[`m:num`;`ty:kexpr`;`fs:kexpr list`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH];
    MATCH_MP_TAC SOURCE_GRADED_TELESCOPE_TAIL THEN EXISTS_TAC `fs:kexpr list` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_RESOLVED_SPINE_FIT]]);;
let source_ctor_value_type_theorems=[
 "SOURCE_TYPED_MEMBER_RETURN_VALUE_PRIOR",SOURCE_TYPED_MEMBER_RETURN_VALUE_PRIOR;
 "SOURCE_RECORDED_RETURN_VALUE_PRIOR",SOURCE_RECORDED_RETURN_VALUE_PRIOR;
 "SOURCE_RECORDED_CONSTRUCTOR_VALUE_BODY",SOURCE_RECORDED_CONSTRUCTOR_VALUE_BODY;
 "SOURCE_RECORDED_CONSTRUCTOR_VALUE_TYPE",SOURCE_RECORDED_CONSTRUCTOR_VALUE_TYPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR VALUE TYPE VERIFIED] %s\n%!" name)source_ctor_value_type_theorems;;
