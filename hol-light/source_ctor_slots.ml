(* The installed constructor's actual curried graph recovers parameter and
   normalized-field fits, then computes the exact tagged payload. *)
open Con_leche;;
open Source_hole_slots;;
open Source_recorded_ctor_assignment;;
let SOURCE_RECORDED_CTOR_SLOTS = prove
 (`!S cval env phi ctx rho values iws p outs j nf closed xs.
   SetTheory S /\ LENGTH xs=LENGTH(source_readCtorFields(source_hiAt ctx 0)nf closed) /\
   spine_slots S(source_recordedCtorAt S cval env phi ctx rho values iws p outs j nf closed)xs /\
   ~(spine_apps S(source_recordedCtorAt S cval env phi ctx rho values iws p outs j nf closed)xs=st_pt S) ==>
   source_spineFit S cval env phi(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs)
     (source_readCtorFields(source_hiAt ctx 0)nf closed)xs /\
   spine_apps S(source_recordedCtorAt S cval env phi ctx rho values iws p outs j nf closed)xs=
     source_injection S(Level_eval phi(source_ctxSort ctx))j xs`,
  REWRITE_TAC[SOURCE_RECORDED_CTOR_AT] THEN MESON_TAC[SOURCE_HOLE_SLOTS_APP]);;
let SOURCE_NAMED_CTOR_PREFIX_SLOTS = prove
 (`!S cval env next out ctx iws p outs cv nf j closed phi values xs.
   SetTheory S /\ LENGTH values=LENGTH(source_formerParameters(source_ctxNumParams ctx)cv) /\
   spine_slots S(source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed phi)(APPEND values xs) /\
   ~(spine_apps S(source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed phi)(APPEND values xs)=st_pt S) ==>
   source_spineFit S next out(Level_substFn phi(cv_lparams cv)(MAP LParam(cv_lparams cv)))(\i. st_empty S)
     (source_formerParameters(source_ctxNumParams ctx)cv)values /\
   spine_apps S(source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed phi)values=
     source_recordedCtorAt S cval env(Level_substFn phi(cv_lparams cv)(MAP LParam(cv_lparams cv)))ctx(\i. st_empty S)values iws p outs j nf closed /\
   spine_slots S(source_recordedCtorAt S cval env(Level_substFn phi(cv_lparams cv)(MAP LParam(cv_lparams cv)))ctx(\i. st_empty S)values iws p outs j nf closed)xs /\
   ~(spine_apps S(source_recordedCtorAt S cval env(Level_substFn phi(cv_lparams cv)(MAP LParam(cv_lparams cv)))ctx(\i. st_empty S)values iws p outs j nf closed)xs=st_pt S)`,
  REWRITE_TAC[SOURCE_NAMED_RECORDED_CTOR;LET_DEF;LET_END_DEF] THEN
  MESON_TAC[SOURCE_HOLE_PREFIX_SLOTS]);;
let SOURCE_NAMED_CTOR_SLOTS_RUN = prove
 (`!S cval env next out ctx iws p outs cv nf j closed phi values xs.
   SetTheory S /\ LENGTH values=LENGTH(source_formerParameters(source_ctxNumParams ctx)cv) /\
   LENGTH xs=LENGTH(source_readCtorFields(source_hiAt ctx 0)nf closed) /\
   spine_slots S(source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed phi)(APPEND values xs) /\
   ~(spine_apps S(source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed phi)(APPEND values xs)=st_pt S) ==>
   source_spineFit S next out(Level_substFn phi(cv_lparams cv)(MAP LParam(cv_lparams cv)))(\i. st_empty S)
     (source_formerParameters(source_ctxNumParams ctx)cv)values /\
   source_spineFit S cval env(Level_substFn phi(cv_lparams cv)(MAP LParam(cv_lparams cv)))
     (source_recordedCarrierFrame S cval env(Level_substFn phi(cv_lparams cv)(MAP LParam(cv_lparams cv)))ctx(\i. st_empty S)values iws p outs)
     (source_readCtorFields(source_hiAt ctx 0)nf closed)xs /\
   spine_apps S(source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed phi)(APPEND values xs)=
     source_injection S(Level_eval(Level_substFn phi(cv_lparams cv)(MAP LParam(cv_lparams cv)))(source_ctxSort ctx))j xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`next:kname->(kname->num)->V`;`out:kenv`;
    `ctx:source_nest_ctx`;`iws:(kname->num)->num->num`;`p:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;
    `cv:constant_val`;`nf:num`;`j:num`;`closed:kexpr`;`phi:kname->num`;`values:V list`;`xs:V list`]SOURCE_NAMED_CTOR_PREFIX_SLOTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[SPINE_APPS_APPEND] THEN
  MATCH_MP_TAC SOURCE_RECORDED_CTOR_SLOTS THEN ASM_REWRITE_TAC[]);;
let source_ctor_slots_theorems=[
 "SOURCE_RECORDED_CTOR_SLOTS",SOURCE_RECORDED_CTOR_SLOTS;
 "SOURCE_NAMED_CTOR_PREFIX_SLOTS",SOURCE_NAMED_CTOR_PREFIX_SLOTS;
 "SOURCE_NAMED_CTOR_SLOTS_RUN",SOURCE_NAMED_CTOR_SLOTS_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR SLOTS VERIFIED] %s\n%!" name)source_ctor_slots_theorems;;
