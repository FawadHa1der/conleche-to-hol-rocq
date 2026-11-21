(* A decoded constructor determines its exact stored return vector.
   Positive index packing recovers that vector from the fitted index
   space, without bounding any source index value or changing its sort. *)
open Con_leche;;
open Source_fitted_decoded_fields;;
open Source_positive_generated_bound;;
let SOURCE_CLASS_RESULT_VALUES = new_definition
 `source_classResultValues S data levels params member (c:num) j xs=
   MAP(\a. interp S(source_lfpFrozenValues(data c))(source_lfpFrozenEnv(data c))a(levels c)
    (source_consValues xs(source_lfpFrame S(data c)(levels c)(params c)(source_lfpCarrier S(data c)(levels c)(params c)))))
    (source_getDefault(source_lfpResults(data c)(member c))j[])`;;
let SOURCE_DECODED_RESULT_TAG = prove
 (`!S count data levels params member u c j xs.
   source_classDecoded S count data levels params member u(c,(j,xs)) ==>
   u=c_unionTagged(st_core S)c
    (source_classPoint S data levels member c(source_classResultValues S data levels params member c j xs))
    (source_lfpInjection(data c)(levels c)(member c)j xs)`,
  REWRITE_TAC[SOURCE_CLASS_DECODED;SOURCE_CLASS_FIT;SOURCE_LFP_FIT;SOURCE_CTOR_FITS_AT;
    SOURCE_CLASS_POINT;SOURCE_CLASS_RESULT_VALUES;SOURCE_INDEX_VALUE;FST;SND] THEN MESON_TAC[]);;
let SOURCE_DECODED_RESULT_INDEX_FIT = prove
 (`!S count data levels params member u c j xs.
   SetTheory S /\ ~(source_lfpIndexLevel(data c)(levels c)(member c)=0) /\
   source_classDecoded S count data levels params member u(c,(j,xs)) ==>
   source_spineFit S(source_lfpFrozenValues(data c))(source_lfpFrozenEnv(data c))
    (levels c)(params c)(source_lfpIndices(data c)(member c))
    (source_classResultValues S data levels params member c j xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_classDecoded S count data levels params member u(c,(j,xs))` THEN
  REWRITE_TAC[SOURCE_CLASS_DECODED;FST;SND] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `i:V` STRIP_ASSUME_TAC))) THEN
  UNDISCH_TAC `source_classFit S data levels params member (c:num) (i:V) j xs` THEN
  REWRITE_TAC[SOURCE_CLASS_FIT;SOURCE_LFP_FIT;SOURCE_CTOR_FITS_AT;SOURCE_INDEX_VALUE;GSYM SOURCE_CLASS_RESULT_VALUES] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `st_mem S i(source_classIndexSpace S data levels params member c)` THEN
  ASM_REWRITE_TAC[SOURCE_CLASS_INDEX_SPACE;SOURCE_LFP_INDEX_SPACE] THEN
  ASM_SIMP_TAC[SOURCE_FIELD_TOWER_MEMBERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `indices:V list` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_classResultValues S data levels params member c j xs=indices` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_POSITIVE_INDEX_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`source_lfpIndexLevel((data:num->source_lfp_datum)c)((levels:num->kname->num)c)((member:num->num)c)`] THEN
    ASM_MESON_TAC[];
    ASM_REWRITE_TAC[]]);;
let SOURCE_DECODED_GENERATED_BOUND = prove
 (`!S count data levels params member u c j xs g rd prefix.
   SetTheory S /\ ~(source_lfpIndexLevel(data c)(levels c)(member c)=0) /\
   source_classDecoded S count data levels params member u(c,(j,xs)) ==>
   source_generatedBound S data member g rd prefix u=
   spine_apps S(source_generatedMotiveValue S g rd prefix c)
    (APPEND(source_classResultValues S data levels params member c j xs)
     [source_lfpInjection(data c)(levels c)(member c)j xs])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`count:num`;`data:num->source_lfp_datum`;`levels:num->kname->num`;
    `params:num->num->V`;`member:num->num`;`u:V`;`c:num`;`j:num`;`xs:V list`]SOURCE_DECODED_RESULT_TAG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SOURCE_GENERATED_BOUND_POSITIVE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_SPINE_FIT_LENGTH THEN
  MAP_EVERY EXISTS_TAC[`S:st_ops`;`source_lfpFrozenValues((data:num->source_lfp_datum)c)`;
    `source_lfpFrozenEnv((data:num->source_lfp_datum)c)`;`(levels:num->kname->num)c`;`(params:num->num->V)c`] THEN
  MATCH_MP_TAC SOURCE_DECODED_RESULT_INDEX_FIT THEN
  MAP_EVERY EXISTS_TAC[`count:num`;`u:V`] THEN ASM_REWRITE_TAC[]);;
let source_decoded_result_values_theorems=[
 "SOURCE_DECODED_RESULT_TAG",SOURCE_DECODED_RESULT_TAG;
 "SOURCE_DECODED_RESULT_INDEX_FIT",SOURCE_DECODED_RESULT_INDEX_FIT;
 "SOURCE_DECODED_GENERATED_BOUND",SOURCE_DECODED_GENERATED_BOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE DECODED RESULT VALUES VERIFIED] %s\n%!" name)source_decoded_result_values_theorems;;
