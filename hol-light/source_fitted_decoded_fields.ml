(* Decoding an element of the fitted domain exposes both the actual
   parameter satisfaction and the stored constructor's field spine. *)
open Con_leche;;
open Source_fitted_class_union;;
let SOURCE_FITTED_DECODED_PARAMETERS = prove
 (`!S count data levels params member u c j xs.
   SetTheory S /\ st_mem S u(source_fittedClassUnion S count data levels params member) /\
   source_classDecoded S count data levels params member u(c,(j,xs)) ==>
   source_lfpParamSat S(data c)(levels c)(params c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_DECODED;FST;SND] THEN STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_FITTED_CLASS_UNION_TAG]);;
let SOURCE_DECODED_STORED_FIELDS = prove
 (`!S count data levels params member u c j xs.
   source_classDecoded S count data levels params member u(c,(j,xs)) ==>
   ?fs. source_nthOption(source_lfpFields(data c)(member c))j=SOME fs /\
    source_spineFit S(source_lfpFrozenValues(data c))(source_lfpFrozenEnv(data c))(levels c)
     (source_lfpFrame S(data c)(levels c)(params c)(source_lfpCarrier S(data c)(levels c)(params c)))fs xs`,
  REWRITE_TAC[SOURCE_CLASS_DECODED;SOURCE_CLASS_FIT;SOURCE_LFP_FIT;SOURCE_CTOR_FITS_AT;FST;SND] THEN
  MESON_TAC[]);;
let source_fitted_decoded_fields_theorems=[
 "SOURCE_FITTED_DECODED_PARAMETERS",SOURCE_FITTED_DECODED_PARAMETERS;
 "SOURCE_DECODED_STORED_FIELDS",SOURCE_DECODED_STORED_FIELDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED DECODED FIELDS VERIFIED] %s\n%!" name)source_fitted_decoded_fields_theorems;;
