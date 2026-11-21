(* Equal decoded majors retain identical full result-index vectors under
   positive packing; this does not constrain the values inside the vector. *)
open Con_leche;;
open Source_class_decoding_identity;;
open Source_decoded_result_values;;
let SOURCE_CLASS_DECODING_RESULTS = prove
 (`!S count data levels params member u k j xs l j' ys.
   SetTheory S /\ ~(source_lfpIndexLevel(data k)(levels k)(member k)=0) /\
   source_classDecoded S count data levels params member u(k,(j,xs)) /\
   source_classDecoded S count data levels params member u(l,(j',ys)) ==>
   k=l /\ source_classResultValues S data levels params member k j xs=
    source_classResultValues S data levels params member l j' ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`count:num`;`data:num->source_lfp_datum`;`levels:num->kname->num`;
    `params:num->num->V`;`member:num->num`;`u:V`;`k:num`;`j:num`;`xs:V list`;
    `l:num`;`j':num`;`ys:V list`]SOURCE_CLASS_DECODING_EQUALITY) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `i:V` STRIP_ASSUME_TAC)) THEN
  SUBST_ALL_TAC(SYM(ASSUME `k:num=l`)) THEN REWRITE_TAC[] THEN
  UNDISCH_TAC `source_classFit (S:st_ops) data levels params member (k:num) (i:V) j (xs:V list)` THEN
  REWRITE_TAC[SOURCE_CLASS_FIT;SOURCE_LFP_FIT;SOURCE_CTOR_FITS_AT;SOURCE_INDEX_VALUE;GSYM SOURCE_CLASS_RESULT_VALUES] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `source_classFit (S:st_ops) data levels params member (k:num) (i:V) j' (ys:V list)` THEN
  REWRITE_TAC[SOURCE_CLASS_FIT;SOURCE_LFP_FIT;SOURCE_CTOR_FITS_AT;SOURCE_INDEX_VALUE;GSYM SOURCE_CLASS_RESULT_VALUES] THEN
  DISCH_THEN(X_CHOOSE_THEN `gs:kexpr list` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC SOURCE_POSITIVE_INDEX_INJECTIVE THEN
  MAP_EVERY EXISTS_TAC[`S:st_ops`;`source_lfpIndexLevel((data:num->source_lfp_datum)k)((levels:num->kname->num)k)((member:num->num)k)`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_decoded_result_identity_theorems=["SOURCE_CLASS_DECODING_RESULTS",SOURCE_CLASS_DECODING_RESULTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE DECODED RESULT IDENTITY VERIFIED] %s\n%!" name)source_decoded_result_identity_theorems;;
