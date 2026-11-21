(* A positive index encoding decodes the complete index vector at its
   recorded arity. No semantic universe bound on those values is needed. *)
open Con_leche;;
open Source_positive_index_packing;;
open Source_generated_bound;;
let SOURCE_GENERATED_BOUND_POSITIVE = prove
 (`!S data levels member g rd prefix c indices major.
   SetTheory S /\ ~(source_lfpIndexLevel(data c)(levels c)(member c)=0) /\
   LENGTH(indices:V list)=LENGTH(source_lfpIndices(data c)(member c)) ==>
   source_generatedBound S data member g rd prefix
    (c_unionTagged(st_core S)c(source_classPoint S data levels member c indices)major)=
   spine_apps S(source_generatedMotiveValue S g rd prefix c)(APPEND indices[major])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_GENERATED_BOUND_TAGGED;SOURCE_GENERATED_MOTIVE;SOURCE_CLASS_POINT] THEN
  MP_TAC(SPECL[`S:st_ops`;`source_lfpIndexLevel((data:num->source_lfp_datum)c)((levels:num->kname->num)c)((member:num->num)c)`;
    `indices:V list`]SOURCE_POSITIVE_INDEX_PROJECTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;
let source_positive_generated_bound_theorems=[
 "SOURCE_GENERATED_BOUND_POSITIVE",SOURCE_GENERATED_BOUND_POSITIVE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVE GENERATED BOUND VERIFIED] %s\n%!" name)source_positive_generated_bound_theorems;;
