(* Actual universe instantiation recovers slots at precisely the declared valuation. *)
open Con_leche;;
open Source_ctor_universe_values;;
let SOURCE_INSTANTIATED_CTOR_SLOTS = prove
 (`!S cval env next out ctx iws p outs cv nf j closed phi us values xs.
   SetTheory S /\ LENGTH values=LENGTH(source_formerParameters(source_ctxNumParams ctx)cv) /\
   LENGTH xs=LENGTH(source_readCtorFields(source_hiAt ctx 0)nf closed) /\
   spine_slots S(source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed(Level_substFn phi(cv_lparams cv)us))(APPEND values xs) /\
   ~(spine_apps S(source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed(Level_substFn phi(cv_lparams cv)us))(APPEND values xs)=st_pt S) ==>
   source_spineFit S next out(Level_substFn phi(cv_lparams cv)us)(\i. st_empty S)
     (source_formerParameters(source_ctxNumParams ctx)cv)values /\
   source_spineFit S cval env(Level_substFn phi(cv_lparams cv)us)
     (source_recordedCarrierFrame S cval env(Level_substFn phi(cv_lparams cv)us)ctx(\i. st_empty S)values iws p outs)
     (source_readCtorFields(source_hiAt ctx 0)nf closed)xs /\
   spine_apps S(source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed(Level_substFn phi(cv_lparams cv)us))(APPEND values xs)=
     source_injection S(Level_eval(Level_substFn phi(cv_lparams cv)us)(source_ctxSort ctx))j xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`next:kname->(kname->num)->V`;`out:kenv`;
    `ctx:source_nest_ctx`;`iws:(kname->num)->num->num`;`p:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;
    `cv:constant_val`;`nf:num`;`j:num`;`closed:kexpr`;`Level_substFn phi(cv_lparams cv)us`;`values:V list`;`xs:V list`]
    SOURCE_NAMED_CTOR_SLOTS_RUN) THEN ASM_REWRITE_TAC[SOURCE_DECLARED_SUBST_RESTRICT]);;
let source_ctor_instantiated_slots_theorems=["SOURCE_INSTANTIATED_CTOR_SLOTS",SOURCE_INSTANTIATED_CTOR_SLOTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR INSTANTIATED SLOTS VERIFIED] %s\n%!" name)source_ctor_instantiated_slots_theorems;;
