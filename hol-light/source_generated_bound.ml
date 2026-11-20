(* The actual class graph bound decodes the class/index/major tag and
   applies the selected generated motive to the stored index arity. *)
open Con_leche;;
open Set_theory_sigma;;
open Set_model_taggedsum;;
open Source_generated_minor_values;;
open Source_motive_selected;;
open Source_fitted_index_projection;;
let SOURCE_GENERATED_MOTIVE_POSITION = new_definition
 `source_generatedMotivePosition g rd c=source_genNumParams g+
   (match source_motiveSlot(SourceClassRead(source_genSlots g)[])(source_callClass rd c) with SOME s -> s | NONE -> 0)`;;
let SOURCE_GENERATED_MOTIVE_VALUE = new_definition
 `source_generatedMotiveValue S g rd prefix c=source_getDefault prefix(source_generatedMotivePosition g rd c)(st_pt S)`;;
let SOURCE_GENERATED_MOTIVE = new_definition
 `source_generatedMotive S data member g rd prefix c index major=
  spine_apps S(source_generatedMotiveValue S g rd prefix c)
    (APPEND(source_projList S(LENGTH(source_lfpIndices(data c)(member c)))index)[major])`;;
let SOURCE_GENERATED_BOUND = new_definition
 `source_generatedBound S data member g rd prefix z=c_natFibre(st_core S)
  (\c. source_generatedMotive S data member g rd prefix c
    (c_sfst(st_core S)(c_ssnd(st_core S)z))(c_ssnd(st_core S)(c_ssnd(st_core S)z)))
  (c_sfst(st_core S)z)`;;
let SOURCE_GENERATED_BOUND_TAGGED = prove
 (`!S data member g rd prefix c index major. SetTheory S ==>
   source_generatedBound S data member g rd prefix(c_unionTagged(st_core S)c index major)=
   source_generatedMotive S data member g rd prefix c index major`,
  SIMP_TAC[SOURCE_GENERATED_BOUND;c_unionTagged;C_SFST_KPAIR;C_SSND_KPAIR;C_NATFIBRE_VNAT;GSYM SET_THEORY]);;
let SOURCE_GENERATED_MOTIVE_VALUE_READING = prove
 (`!g rd c s S cval env phi rho prefix.
   source_prefixBinders g=SOME(source_genPrefix g) /\ LENGTH(source_genParams g)=source_genNumParams g /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])(source_callClass rd c)=SOME s /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix ==>
   source_generatedMotiveValue S g rd prefix c=
    interp S cval env(source_readAt(LENGTH(source_genPrefix g))(source_motVar g(source_callClass rd c)))phi(source_consValues prefix rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `s<LENGTH(source_genSlots g)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`SourceClassRead(source_genSlots g)[]`;`source_callClass rd c`;`s:num`]SOURCE_MOTIVE_SLOT_RANK) THEN
    ASM_REWRITE_TAC[SOURCE_READ_SLOTS] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_genNumParams g+s<LENGTH(prefix:V list)` ASSUME_TAC THENL
   [SUBGOAL_THEN `LENGTH(prefix:V list)=source_genNumParams g+LENGTH(source_genSlots g)` SUBST1_TAC THENL
     [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH;SOURCE_READ_FIELDS_LENGTH;SOURCE_PREFIX_BINDERS_LENGTH];ASM_REWRITE_TAC[LT_ADD_LCANCEL]];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_GENERATED_MOTIVE_VALUE;SOURCE_GENERATED_MOTIVE_POSITION;SOURCE_GET_DEFAULT] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC SOURCE_SELECTED_MOTIVE_VALUE THEN ASM_REWRITE_TAC[]);;
let SOURCE_GENERATED_BOUND_FITTED = prove
 (`!S data levels params member g rd prefix c indices major.
   SetTheory S /\
   source_fieldBounds S(source_lfpFrozenValues(data c))(source_lfpFrozenEnv(data c))(levels c)(params c)
    (source_lfpIndexLevel(data c)(levels c)(member c))(source_lfpIndices(data c)(member c)) /\
   source_spineFit S(source_lfpFrozenValues(data c))(source_lfpFrozenEnv(data c))(levels c)(params c)
    (source_lfpIndices(data c)(member c))indices ==>
   source_generatedBound S data member g rd prefix
    (c_unionTagged(st_core S)c(source_classPoint S data levels member c indices)major)=
   spine_apps S(source_generatedMotiveValue S g rd prefix c)(APPEND indices[major])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_GENERATED_BOUND_TAGGED;SOURCE_GENERATED_MOTIVE;SOURCE_CLASS_POINT] THEN
  MP_TAC(SPECL[`S:st_ops`;`source_lfpFrozenValues((data:num->source_lfp_datum)c)`;`source_lfpFrozenEnv((data:num->source_lfp_datum)c)`;`(levels:num->kname->num)c`;
   `(params:num->num->V)c`;`source_lfpIndexLevel((data:num->source_lfp_datum)c)(levels c)(member c)`;`source_lfpIndices((data:num->source_lfp_datum)c)(member c)`;
   `indices:V list`]SOURCE_FITTED_INDEX_PROJECTION) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;
let source_generated_bound_theorems=[
 "SOURCE_GENERATED_BOUND_TAGGED",SOURCE_GENERATED_BOUND_TAGGED;
 "SOURCE_GENERATED_MOTIVE_VALUE_READING",SOURCE_GENERATED_MOTIVE_VALUE_READING;
 "SOURCE_GENERATED_BOUND_FITTED",SOURCE_GENERATED_BOUND_FITTED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED BOUND VERIFIED] %s\n%!" name)source_generated_bound_theorems;;
